module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Forward.Defect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Forward.Normalize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Change.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Change.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Bounds.Pair
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

/-! Recover the linear advance and nonlinear field modulo constants, then change laws under the common likelihood cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Forward

open Filter Finset Reference MeasureTheory
open Recovery.Letter (Word)
open Meet (PositiveScale)
open Meet.Reading (Hilbert)
open Chain.Scale.Report.Gain.Carrier (Decays summed_scale sharpen)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Tier (decays_sub zero_decays sharpen_decays
  zeroMean_sum zeroMean_decays Slim lp_smul)
open Chain.Scale.Report.Gain.Carrier.Balance (NormLE ApproxShifts flow)
open Update (Layers)
open scoped Classical

variable {A I T : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {l : Filter I} {p q : I → Letters A} {a : I → ℝ} {d k n : ℕ}
    {F G H U V : I → Layers A} {D e b : ℝ}
    {hp : ∀ i S x, 0 < entries (p i) S x} {hh : ∀ i, Homogeneous (p i)}
    {X Y : ∀ i, Hilbert (p i)} {S : Finset T}

open Selection.Speed.Depth.Radial.Magnetic.Word.Fold
open Actual.Update.Ring (Step Physical input input_pos)
open Actual.Update.Clip (order)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier.Balance (display)
open NonGaussian

local notation "Ω" => SpinConfiguration 2
variable [Nonempty A] {ν : ProbabilityMeasure Ω} {η : ℝ}
    {m M : ℕ} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {hq : ∀ i S x, 0 < entries (q i) S x}
    (hstep : ∀ᶠ i in l, Step ν hc (p i) (q i) η)
    (hr : Physical ν η) (hs : Potential.Screen ν η)

open Chain.Scale.Report.Gain.Carrier (advance)
open Actual.Update.Field (raw)
open Actual.Overlap (stage)
open Potential.Change (cut)

omit [Nonempty A] in
theorem Light.zero (l : Filter I) (p : I → Letters A) (hk : 1 ≤ k) :
    Light l p k (fun _ => 0) :=
  ⟨1,one_pos,1,one_pos,.of_forall fun _ =>
    (zero_decays hk).mono le_rfl le_rfl zero_le_one⟩

omit [Nonempty A] in
theorem Light.constant (h : Light l p 2 F) (hg : Light l p 2 G) :
    ∀ᶠ i in l, ∃ c : ℝ,
      summed (p i) (F i) = summed (p i) (G i) +
        summed (p i) (Update.Power.center (p i) (F i-G i)) + c • (Hilbert.tests (p i)).one := by
  obtain ⟨e,he,_,_,ht⟩ := h.sub hg one_le_two
  filter_upwards [ht,h.sum_sub hg] with i hi hu
  obtain ⟨c,hc⟩ := zeroMean_sum he (le_refl 1) hi
  change summed (p i) (F i-G i) - summed (p i) (Update.Power.center (p i) (F i-G i)) = _ at hc
  refine ⟨c,?_⟩
  rw [← hc,hu]
  abel

include hstep hr in
theorem leading (hp : ∀ i S x, 0 < entries (p i) S x)
    (hq : ∀ i S x, 0 < entries (q i) S x)
    (hh : ∀ i, Homogeneous (p i))
    (h : Light l p (strength d 2) V) :
    Light l q 2 (fun i => raw hc (hp i) 0 (V i)) ∧
      ∀ᶠ i in l, ∀ ht : K.push (p i) = q i,
        summed (q i) (raw hc (hp i) 0 (V i)) = advance (hh i) (hp i) ht (summed (p i) (V i)) := by
  have hv := Light.raw hstep hr two_pos hp hq (h.lower
    (strength_input 2 (mem_range.mpr (Nat.succ_pos d))))
  refine ⟨hv,?_⟩
  obtain ⟨e,he,_,_,h₁⟩ := h.lower (strength_high ..)
  obtain ⟨c,hc',_,_,h₂⟩ := hv
  filter_upwards [h₁,h₂] with i hi hu ht
  rw [← Line.first hc (hp i) (V i) (V i)] at hu ⊢
  exact Overlap.leading hc (hp i) (hq i) (hh i) ht he hi hc' hu

include hstep hr hs in
theorem radial (hp : ∀ i S x, 0 < entries (p i) S x)
    (hq : ∀ i S x, 0 < entries (q i) S x)
    (hh : ∀ i, Homogeneous (p i))
    (h : Light l p (strength d 2) V) :
    ∀ᶠ i in l, ∀ ht : K.push (p i) = q i, ∃ c : ℝ,
      summed (q i) (Line.integral hc (hp i) d 0 (V i)) =
        advance (hh i) (hp i) ht (summed (p i) (V i)) +
        summed (q i) (stage hc (hp i) (q i) d (V i)) +
        c • (Hilbert.tests (q i)).one := by
  obtain ⟨hv,h₁⟩ := leading hstep hr hp hq hh h
  have h₂ := Light.line hstep hs le_rfl hp hq
    (Light.zero _ _ (one_le_two.trans (strength_high d 2))) h
  filter_upwards [h₁,h₂.constant hv] with i hi he ht
  obtain ⟨c,hc⟩ := he
  rw [Line.radial_center,hi ht] at hc
  exact ⟨c,hc⟩

include hstep hr hs in
theorem displaced (hp : ∀ i S x, 0 < entries (p i) S x)
    (hq : ∀ i S x, 0 < entries (q i) S x)
    (hh : ∀ i, Homogeneous (p i))
    (h : Light l p (strength d 2) H) (hv : Light l p (strength d 2) V)
    (hg : Light l q 2 (fun i => Line.defect hc (hp i) (q i) d (H i) (V i))) :
    ∀ᶠ i in l, ∀ ht : K.push (p i) = q i, ∃ c : ℝ,
      summed (q i) (Line.integral hc (hp i) d (H i) (V i)) =
        advance (hh i) (hp i) ht (summed (p i) (V i)) +
        (summed (q i) (stage hc (hp i) (q i) d (H i+V i)) -
          summed (q i) (stage hc (hp i) (q i) d (H i)) -
          summed (q i) (Line.defect hc (hp i) (q i) d (H i) (V i))) +
        c • (Hilbert.tests (q i)).one := by
  obtain ⟨h₀,h₁⟩ := leading hstep hr hp hq hh hv
  have h₂ := Light.line hstep hs le_rfl hp hq h hv
  have h₃ := Light.stage hstep hr two_pos hp hq h
  have h₄ := Light.stage hstep hr two_pos hp hq (h.add hv
    (one_le_two.trans (strength_high d 2)))
  filter_upwards [h₁,h₂.constant h₀,(h₄.sub h₃ one_le_two).sum_sub hg,h₄.sum_sub h₃]
    with i hi he ht' hu ht
  obtain ⟨c,hc⟩ := he
  rw [Line.centered,hi ht,ht',hu] at hc
  exact ⟨c,hc⟩

omit [Nonempty A] in
theorem weighted {F G : T → I → Layers A} {r : T → ℝ}
    (hy : PositiveScale l a) (hk : 1 ≤ k)
    (hF : ∀ j ∈ S, Light l q 2 (fun i => sharpen (p i) (q i) (F j i)))
    (hG : ∀ j ∈ S, Light l q 2 (G j))
    {hh : ∀ i, Homogeneous (q i)}
    (h : ∀ j ∈ S, ∀ᶠ i in l, NormLE (q i) k (a i^n)
      (summed (q i) (sharpen (p i) (q i) (F j i)) - summed (q i) (G j i))) :
    Shift l a hh hq k n (fun i =>
      summed (q i) (sharpen (p i) (q i) (∑ j ∈ S, r j • F j i)) -
        summed (q i) (∑ j ∈ S, r j • G j i)) := by
  let Z (j : T) (i : I) := summed (q i) (sharpen (p i) (q i) (F j i)) - summed (q i) (G j i)
  have step (j) (hj : j ∈ S) : Shift l a hh hq k n (Z j) := by
    refine Shift.of_norm _ _ ?_
    filter_upwards [h j hj] with i hi
    refine ⟨0,?_⟩
    rwa [zero_smul,sub_zero]
  have hu := Shift.sum (G := fun j i => r j • Z j i) (S := S)
    (fun j hj => (step j hj).scale hk (r j)) hy hk
  refine hu.congr ?_
  have hf := Light.distribute (S := S)
    (G := fun j i => r j • sharpen (p i) (q i) (F j i)) (fun j hj => (hF j hj).scale _)
  have hg := Light.distribute (S := S) (G := fun j i => r j • G j i)
    (fun j hj => (hG j hj).scale _)
  filter_upwards [hf,hg] with i hf hg
  have he : sharpen (p i) (q i) (∑ j ∈ S, r j • F j i) =
      ∑ j ∈ S, r j • sharpen (p i) (q i) (F j i) := by
    change cut (p i) (q i) _ = _
    rw [map_sum]
    exact sum_congr rfl fun j _ => map_smul (cut (p i) (q i)) _ _
  rw [he,hf,hg,← sum_sub_distrib]
  simp only [Z,smul_sub,summed_scale]

omit [Nonempty A] in
theorem pass (hy : PositiveScale l a) (hk : 2 ≤ k)
    (hp : ∀ i S x, 0 < entries (p i) S x) (hq : ∀ i S x, 0 < entries (q i) S x)
    (hh : ∀ i, Homogeneous (q i))
    (hne : Bounds.Near l a p q)
    (h : Light l p (2*k) F)
    (he : ∀ᶠ i in l, ∃ c : ℝ,
      NormLE (p i) k (a i^(n+1)) (summed (p i) (F i) - c • (Hilbert.tests (p i)).one)) :
    Shift l a hh hq k n (fun i => summed (q i) (sharpen (p i) (q i) (F i))) := by
  obtain ⟨e,he',C,hC,h⟩ := h
  let c (i : I) := Classical.epsilon fun r : ℝ =>
    NormLE (p i) k (a i^(n+1)) (summed (p i) (F i) - r • (Hilbert.tests (p i)).one)
  have hv : ∀ᶠ i in l, NormLE (p i) k (a i^(n+1))
      (summed (p i) (F i) - c i • (Hilbert.tests (p i)).one) :=
    he.mono fun _ hi => Classical.epsilon_spec hi
  have ht := Potential.Change.transfer hy hp hq hne hk (Nat.succ_pos n) he' hC h hv
  exact Shift.of_norm hh hq (ht.mono fun i hi => ⟨c i,hi⟩)

omit [Nonempty A] in
theorem difference (hp : ∀ i S x, 0 < entries (p i) S x)
    (hq : ∀ i S x, 0 < entries (q i) S x)
    (h : Light l p 2 F) (hg : Light l p 2 G) :
    ∀ᶠ i in l, summed (q i) (sharpen (p i) (q i) (F i - G i)) =
      summed (q i) (sharpen (p i) (q i) (F i)) -
        summed (q i) (sharpen (p i) (q i) (G i)) := by
  filter_upwards [(h.move one_le_two hp hq).sum_sub (hg.move one_le_two hp hq)] with i hi
  rw [Potential.Change.sharpen_sub]
  exact hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Forward
end
