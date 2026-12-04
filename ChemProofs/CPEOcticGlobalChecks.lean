module

public import ChemProofs.CPEOcticCoverPart0
public import ChemProofs.CPEOcticCoverPart1
public import ChemProofs.CPEOcticCoverPart2
public import ChemProofs.CPEOcticCoverPart3
public import ChemProofs.CPEOcticCoverPart4
public import ChemProofs.CPEOcticCoverPart5
public import ChemProofs.CPEOcticCoverPart6
public import ChemProofs.CPEOcticCoverPart7

@[expose] public section
namespace ChemProofs.CPERecovery.Cert

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem exterior_cover : Covered affineOuterLeaf (physicalRect) :=
  (Covered.split
    (Covered.split
      (Covered.split
        (Covered.split
          (Covered.split checkedTile0 checkedTile1)
          (Covered.split checkedTile2 checkedTile3))
        (Covered.split
          (Covered.split checkedTile4 checkedTile5)
          (Covered.split checkedTile6 checkedTile7)))
      (Covered.split
        (Covered.split
          (Covered.split checkedTile8 checkedTile9)
          (Covered.split checkedTile10 (Covered.split checkedTile11 checkedTile12)))
        (Covered.split
          (Covered.split
            checkedTile13
            (Covered.split
              checkedTile14
              (Covered.split
                (Covered.split
                  checkedTile15
                  (Covered.split (Covered.split checkedTile16 checkedTile17) checkedTile18))
                checkedTile19)))
          (Covered.split
            (Covered.split
              (Covered.split
                checkedTile20
                (Covered.split
                  (Covered.split
                    (Covered.split checkedTile21 checkedTile22)
                    (Covered.split checkedTile23 checkedTile24))
                  (Covered.split
                    (Covered.split (Covered.split checkedTile25 checkedTile26) checkedTile27)
                    checkedTile28)))
              (Covered.split
                (Covered.split
                  (Covered.split checkedTile29 (Covered.split checkedTile30 checkedTile31))
                  (Covered.split (Covered.split checkedTile32 checkedTile33) checkedTile34))
                (Covered.split
                  checkedTile35
                  (Covered.split checkedTile36 (Covered.split checkedTile37 checkedTile38)))))
            (Covered.split
              (Covered.split
                (Covered.split checkedTile39 (Covered.split checkedTile40 checkedTile41))
                (Covered.split
                  checkedTile42
                  (Covered.split
                    (Covered.split
                      checkedTile43
                      (Covered.split
                        checkedTile44
                        (Covered.split
                          (Covered.split checkedTile45 (Covered.split checkedTile46 checkedTile47))
                          (Covered.split
                            (Covered.split checkedTile48 checkedTile49)
                            (Covered.split checkedTile50 checkedTile51)))))
                    (Covered.split
                      checkedTile52
                      (Covered.split (Covered.split checkedTile53 checkedTile54) checkedTile55)))))
              (Covered.split
                (Covered.split
                  (Covered.split
                    checkedTile56
                    (Covered.split
                      (Covered.split checkedTile57 checkedTile58)
                      (Covered.split
                        checkedTile59
                        (Covered.split
                          (Covered.split checkedTile60 (Covered.split checkedTile61 checkedTile62))
                          (Covered.split
                            (Covered.split checkedTile63 (Covered.split checkedTile64 checkedTile65))
                            (Covered.split checkedTile66 checkedTile67))))))
                  (Covered.split
                    (Covered.split
                      (Covered.split checkedTile68 checkedTile69)
                      (Covered.split
                        checkedTile70
                        (Covered.split
                          (Covered.split
                            checkedTile71
                            (Covered.split checkedTile72 (Covered.split checkedTile73 checkedTile74)))
                          (Covered.split
                            (Covered.split checkedTile75 (Covered.split checkedTile76 checkedTile77))
                            (Covered.split checkedTile78 checkedTile79)))))
                    (Covered.split
                      (Covered.split
                        (Covered.split
                          (Covered.split
                            checkedTile80
                            (Covered.split checkedTile81 (Covered.split checkedTile82 checkedTile83)))
                          (Covered.split
                            (Covered.split checkedTile84 (Covered.split checkedTile85 checkedTile86))
                            (Covered.split checkedTile87 checkedTile88)))
                        (Covered.split
                          (Covered.split (Covered.split checkedTile89 checkedTile90) checkedTile91)
                          checkedTile92))
                      (Covered.split
                        (Covered.split
                          (Covered.split (Covered.split checkedTile93 checkedTile94) checkedTile95)
                          checkedTile96)
                        checkedTile97))))
                (Covered.split
                  (Covered.split
                    (Covered.split
                      (Covered.split
                        (Covered.split
                          (Covered.split checkedTile98 (Covered.split checkedTile99 checkedTile100))
                          (Covered.split
                            (Covered.split checkedTile101 checkedTile102)
                            (Covered.split checkedTile103 checkedTile104)))
                        (Covered.split
                          (Covered.split (Covered.split checkedTile105 checkedTile106) checkedTile107)
                          checkedTile108))
                      (Covered.split
                        (Covered.split
                          (Covered.split (Covered.split checkedTile109 checkedTile110) checkedTile111)
                          checkedTile112)
                        checkedTile113))
                    checkedTile114)
                  checkedTile115)))))))
    (Covered.split
      (Covered.split
        (Covered.split
          (Covered.split
            checkedTile116
            (Covered.split
              (Covered.split
                checkedTile117
                (Covered.split
                  (Covered.split checkedTile118 (Covered.split checkedTile119 checkedTile120))
                  (Covered.split
                    (Covered.split (Covered.split checkedTile121 checkedTile122) checkedTile123)
                    checkedTile124)))
              (Covered.split
                (Covered.split
                  (Covered.split checkedTile125 (Covered.split checkedTile126 checkedTile127))
                  (Covered.split (Covered.split checkedTile128 checkedTile129) checkedTile130))
                (Covered.split checkedTile131 checkedTile132))))
          (Covered.split
            (Covered.split
              (Covered.split
                checkedTile133
                (Covered.split
                  (Covered.split checkedTile134 (Covered.split checkedTile135 checkedTile136))
                  (Covered.split
                    (Covered.split checkedTile137 (Covered.split checkedTile138 checkedTile139))
                    checkedTile140)))
              (Covered.split
                (Covered.split
                  (Covered.split checkedTile141 (Covered.split checkedTile142 checkedTile143))
                  (Covered.split
                    (Covered.split checkedTile144 checkedTile145)
                    (Covered.split checkedTile146 checkedTile147)))
                (Covered.split
                  (Covered.split checkedTile148 checkedTile149)
                  (Covered.split checkedTile150 checkedTile151))))
            (Covered.split
              (Covered.split
                (Covered.split checkedTile152 checkedTile153)
                (Covered.split checkedTile154 checkedTile155))
              (Covered.split (Covered.split checkedTile156 checkedTile157) checkedTile158))))
        (Covered.split
          (Covered.split
            (Covered.split
              (Covered.split
                (Covered.split
                  checkedTile159
                  (Covered.split checkedTile160 (Covered.split checkedTile161 checkedTile162)))
                (Covered.split
                  (Covered.split
                    (Covered.split checkedTile163 checkedTile164)
                    (Covered.split
                      (Covered.split checkedTile165 checkedTile166)
                      (Covered.split
                        checkedTile167
                        (Covered.split
                          (Covered.split
                            checkedTile168
                            (Covered.split checkedTile169 (Covered.split checkedTile170 checkedTile171)))
                          (Covered.split
                            (Covered.split checkedTile172 (Covered.split checkedTile173 checkedTile174))
                            (Covered.split checkedTile175 checkedTile176))))))
                  (Covered.split
                    (Covered.split
                      (Covered.split checkedTile177 checkedTile178)
                      (Covered.split
                        checkedTile179
                        (Covered.split
                          (Covered.split checkedTile180 (Covered.split checkedTile181 checkedTile182))
                          (Covered.split
                            (Covered.split checkedTile183 (Covered.split checkedTile184 checkedTile185))
                            (Covered.split checkedTile186 checkedTile187)))))
                    (Covered.split
                      (Covered.split
                        (Covered.split
                          (Covered.split checkedTile188 (Covered.split checkedTile189 checkedTile190))
                          (Covered.split
                            (Covered.split checkedTile191 checkedTile192)
                            (Covered.split (Covered.split checkedTile193 checkedTile194) checkedTile195)))
                        (Covered.split
                          (Covered.split (Covered.split checkedTile196 checkedTile197) checkedTile198)
                          checkedTile199))
                      (Covered.split
                        (Covered.split
                          (Covered.split (Covered.split checkedTile200 checkedTile201) checkedTile202)
                          checkedTile203)
                        checkedTile204)))))
              (Covered.split
                (Covered.split
                  (Covered.split checkedTile205 (Covered.split checkedTile206 checkedTile207))
                  checkedTile208)
                (Covered.split
                  (Covered.split
                    (Covered.split
                      (Covered.split
                        (Covered.split
                          (Covered.split
                            checkedTile209
                            (Covered.split checkedTile210 (Covered.split checkedTile211 checkedTile212)))
                          (Covered.split checkedTile213 (Covered.split checkedTile214 checkedTile215)))
                        (Covered.split
                          (Covered.split (Covered.split checkedTile216 checkedTile217) checkedTile218)
                          checkedTile219))
                      checkedTile220)
                    checkedTile221)
                  checkedTile222)))
            (Covered.split
              (Covered.split
                (Covered.split
                  (Covered.split
                    (Covered.split
                      (Covered.split
                        (Covered.split
                          (Covered.split
                            checkedTile223
                            (Covered.split checkedTile224 (Covered.split checkedTile225 checkedTile226)))
                          (Covered.split
                            (Covered.split checkedTile227 (Covered.split checkedTile228 checkedTile229))
                            (Covered.split checkedTile230 checkedTile231)))
                        (Covered.split
                          (Covered.split (Covered.split checkedTile232 checkedTile233) checkedTile234)
                          checkedTile235))
                      (Covered.split
                        (Covered.split
                          (Covered.split (Covered.split checkedTile236 checkedTile237) checkedTile238)
                          checkedTile239)
                        checkedTile240))
                    checkedTile241)
                  checkedTile242)
                checkedTile243)
              checkedTile244))
          (Covered.split checkedTile245 checkedTile246)))
      (Covered.split
        (Covered.split
          (Covered.split
            (Covered.split
              (Covered.split
                (Covered.split
                  (Covered.split
                    (Covered.split (Covered.split checkedTile247 checkedTile248) checkedTile249)
                    checkedTile250)
                  (Covered.split checkedTile251 checkedTile252))
                (Covered.split checkedTile253 checkedTile254))
              (Covered.split
                (Covered.split (Covered.split checkedTile255 checkedTile256) checkedTile257)
                checkedTile258))
            checkedTile259)
          (Covered.split checkedTile260 checkedTile261))
        (Covered.split
          (Covered.split checkedTile262 checkedTile263)
          (Covered.split checkedTile264 checkedTile265)))))

theorem continuation_cover : Covered stripLeaf (stripRect) :=
  (Covered.split
    (Covered.split
      (Covered.split
        (Covered.split
          (Covered.split
            (Covered.split checkedTile266 checkedTile267)
            (Covered.split checkedTile268 checkedTile269))
          (Covered.split
            (Covered.split checkedTile270 checkedTile271)
            (Covered.split checkedTile272 checkedTile273)))
        (Covered.split
          (Covered.split
            (Covered.split checkedTile274 checkedTile275)
            (Covered.split checkedTile276 checkedTile277))
          (Covered.split
            (Covered.split checkedTile278 checkedTile279)
            (Covered.split checkedTile280 checkedTile281))))
      (Covered.split
        (Covered.split
          (Covered.split
            (Covered.split checkedTile282 checkedTile283)
            (Covered.split checkedTile284 checkedTile285))
          (Covered.split
            (Covered.split checkedTile286 checkedTile287)
            (Covered.split checkedTile288 checkedTile289)))
        (Covered.split
          (Covered.split
            (Covered.split checkedTile290 checkedTile291)
            (Covered.split checkedTile292 checkedTile293))
          (Covered.split
            (Covered.split checkedTile294 checkedTile295)
            (Covered.split checkedTile296 checkedTile297)))))
    (Covered.split
      (Covered.split
        (Covered.split
          (Covered.split
            (Covered.split checkedTile298 checkedTile299)
            (Covered.split checkedTile300 checkedTile301))
          (Covered.split
            (Covered.split checkedTile302 checkedTile303)
            (Covered.split checkedTile304 checkedTile305)))
        (Covered.split
          (Covered.split
            (Covered.split checkedTile306 checkedTile307)
            (Covered.split checkedTile308 checkedTile309))
          (Covered.split
            (Covered.split checkedTile310 checkedTile311)
            (Covered.split checkedTile312 checkedTile313))))
      (Covered.split
        (Covered.split
          (Covered.split
            (Covered.split checkedTile314 checkedTile315)
            (Covered.split checkedTile316 checkedTile317))
          (Covered.split
            (Covered.split checkedTile318 checkedTile319)
            (Covered.split checkedTile320 checkedTile321)))
        (Covered.split
          (Covered.split
            (Covered.split checkedTile322 checkedTile323)
            (Covered.split checkedTile324 checkedTile325))
          (Covered.split
            (Covered.split checkedTile326 checkedTile327)
            (Covered.split checkedTile328 checkedTile329))))))

theorem lower_cover : Covered lowerLeaf (edgeRect wideE.lo) :=
  (Covered.split
    (Covered.split checkedTile330 checkedTile331)
    (Covered.split
      (Covered.split checkedTile332 checkedTile333)
      (Covered.split checkedTile334 checkedTile335)))

theorem upper_cover : Covered upperLeaf (edgeRect wideE.hi) :=
  (Covered.split
    (Covered.split checkedTile336 checkedTile337)
    (Covered.split
      (Covered.split checkedTile338 checkedTile339)
      (Covered.split checkedTile340 checkedTile341)))

end ChemProofs.CPERecovery.Cert
