"""Run independent public searches. Results are live and time-dependent."""
import json
import re
import sys
import time
from html import unescape
from urllib.parse import urlencode
from urllib.request import urlopen

sys.stdout.reconfigure(encoding="utf-8")


def get(base, **params):
    url = base + "?" + urlencode(params)
    print(url)
    try:
        with urlopen(url, timeout=15) as f:
            return f.read().decode()
    except Exception as exc:
        print(str(exc))
        return ""


def strip_tags(s):
    return unescape(re.sub("<[^>]*>", "", s))


for query in ["Gatzweiler", "Krattenthaler", "2502.06032", "fake Gaussian", 
              "shifted cyclotomic", "q-binomial", "cyclotomic quotient"]:
    page = get("https://isitsolved.com/search", q=query)
    for heading in re.findall(r'<p class="srch__n">(.*?)</p>', page):
        print(strip_tags(heading))
    for path, title in re.findall(r'<li><a href="([^"]+)"><span class="srch__kind[^>]*>[^<]*</span><b>(.*?)</b>', page):
        print(path, strip_tags(title))

for query in ['"Gatzweiler" AND "Krattenthaler"', '"2502.06032"',
              '"shifted cyclotomic"', '"fake Gaussian" AND "polynomial"',
              '"Gaussian binomial" AND "quotient" AND "positivity"']:
    data = get("https://zenodo.org/api/records", q=query, size=25)
    if data:
        record = json.loads(data)["hits"]
        print(record["total"])
        for hit in record["hits"]:
            print(hit["id"], hit["metadata"].get("title"))
    time.sleep(0.8)

for site in ["mathoverflow", "math"]:
    for query in ["Gatzweiler", "2502.06032", '"fake Gaussian"', '"shifted cyclotomic"', 
                  '"cyclotomic generating functions"', '"q-binomial" "quotient" "positivity"', 
                  '"q-binomial" "nonnegative coefficients"', '"cyclotomic" "nonnegative coefficients"']:
        data = get("https://api.stackexchange.com/2.3/search/advanced", site=site, q=query, pagesize=100)
        if data:
            group = json.loads(data)
            print(len(group["items"]), "more pages", group.get("has_more"))
            for hit in group["items"]:
                print(hit["link"], unescape(hit["title"]))
            time.sleep(group.get("backoff", 0.4))
