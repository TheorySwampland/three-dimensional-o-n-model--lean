module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Chart.Normalize

/-! Use the same direction for two responses after an analytic
coordinate change. The two width-dependent readouts enter linearly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint

open ContinuousLinearMap (compL fst snd inl inr)
open Table (Map)
open Chart (analytic_comp)

variable {Ω Λ G S T : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup T] [NormedSpace ℝ T]

def Readout (Ω Λ G S T : Type) [MeasurableSpace Ω] [MeasurableSpace Λ]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup T] [NormedSpace ℝ T] :=
  (S →L[ℝ] G →L[ℝ] Map Ω) × (T →L[ℝ] G →L[ℝ] Map Λ)

instance : NormedAddCommGroup (Readout Ω Λ G S T) :=
  inferInstanceAs (NormedAddCommGroup
    ((S →L[ℝ] G →L[ℝ] Map Ω) × (T →L[ℝ] G →L[ℝ] Map Λ)))

instance : NormedSpace ℝ (Readout Ω Λ G S T) :=
  inferInstanceAs (NormedSpace ℝ
    ((S →L[ℝ] G →L[ℝ] Map Ω) × (T →L[ℝ] G →L[ℝ] Map Λ)))

def Readout.both (a : S →L[ℝ] G →L[ℝ] Map Ω) (b : T →L[ℝ] G →L[ℝ] Map Λ) :
    Readout Ω Λ G S T := (a,b)

theorem Readout.both_norm (a : S →L[ℝ] G →L[ℝ] Map Ω) (b : T →L[ℝ] G →L[ℝ] Map Λ) :
    ‖Readout.both a b‖ = max ‖a‖ ‖b‖ := rfl

def Readout.first : Readout Ω Λ G S T →L[ℝ] S →L[ℝ] G →L[ℝ] Map Ω :=
  fst ℝ (S →L[ℝ] G →L[ℝ] Map Ω) (T →L[ℝ] G →L[ℝ] Map Λ)

def Readout.second : Readout Ω Λ G S T →L[ℝ] T →L[ℝ] G →L[ℝ] Map Λ :=
  snd ℝ (S →L[ℝ] G →L[ℝ] Map Ω) (T →L[ℝ] G →L[ℝ] Map Λ)

def couple (s : S) (t : T) (C : G →L[ℝ] G) :
    Readout Ω Λ G S T →L[ℝ] G →L[ℝ] Map (Ω ⊕ Λ) :=
  (compL ℝ G _ _ (pair.comp (inl ℝ (Map Ω) (Map Λ)))).comp
    (Readout.first.flip s) +
  (compL ℝ G _ _ (pair.comp (inr ℝ (Map Ω) (Map Λ)))).comp
    (((compL ℝ G G (Map Λ)).flip C).comp
      (Readout.second.flip t))

theorem couple_apply (s : S) (t : T) (C : G →L[ℝ] G)
    (a : S →L[ℝ] G →L[ℝ] Map Ω) (b : T →L[ℝ] G →L[ℝ] Map Λ) (g : G) :
    couple s t C (Readout.both a b) g = pair (a s g,b t (C g)) := by
  change pair (a s g,(0 : Map Λ)) + pair ((0 : Map Ω),b t (C g)) = _
  rw [← map_add,Prod.mk_add_mk,add_zero,zero_add]

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : X} {s : X → S} {t : X → T} {C : X → G →L[ℝ] G}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxSize 1024 in
theorem analytic_couple (hs : AnalyticAt ℝ s x) (ht : AnalyticAt ℝ t x)
    (hC : AnalyticAt ℝ C x) :
    AnalyticAt ℝ (fun y => couple (Ω := Ω) (Λ := Λ) (s y) (t y) (C y)) x := by
  let L := Readout.first (Ω := Ω) (Λ := Λ) (G := G) (S := S) (T := T)
  let R := Readout.second (Ω := Ω) (Λ := Λ) (G := G) (S := S) (T := T)
  let A := compL ℝ G _ _ (pair.comp (inl ℝ (Map Ω) (Map Λ)))
  let B := compL ℝ G _ _ (pair.comp (inr ℝ (Map Ω) (Map Λ)))
  have hu := (ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := S)
    (F := Readout Ω Λ G S T →L[ℝ] G →L[ℝ] Map Ω) L.flip (s x)).comp hs
  have hv := (ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := T)
    (F := Readout Ω Λ G S T →L[ℝ] G →L[ℝ] Map Λ) R.flip (t x)).comp ht
  have hw := analytic_comp ((ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := G →L[ℝ] G)
    (F := (G →L[ℝ] Map Λ) →L[ℝ] G →L[ℝ] Map Λ) (compL ℝ G G (Map Λ)).flip (C x)).comp hC) hv
  exact (analytic_comp (analyticAt_const (v := A)) hu).add
    (analytic_comp (analyticAt_const (v := B)) hw)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint
end
