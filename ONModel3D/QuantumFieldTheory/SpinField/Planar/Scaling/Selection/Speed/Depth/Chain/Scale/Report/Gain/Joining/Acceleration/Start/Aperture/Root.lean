module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Vary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Collar

/-! For sufficiently small spherical cutoffs the active root in a native chart sees exactly its original physical pins. The assertion holds for every insertion point at once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture

open Network Network.Flow
open Network.Flow.Mark (Book Space word Leg)
open QFTInfra.Foundation (Point)
open Letter.Period.Magnetic.Insertion
open Letter.Period.Magnetic.Insertion.Tree.Route (hit)
open Letter.Period.Magnetic.Insertion.Chain (up down any_cut)
open Letter.Period.Magnetic.Insertion.Tree.Route.Remote (count_left count_right count_drop)
open Network.Flow.Room (Cut Proper)
open Finset Filter
open scoped Classical

variable {κ J : Type} [CommRing J] [Algebra ℝ J] [Fintype κ]
    (b : Book κ) (L : Space J →ₗ[J] J) (K : Point 2 → Space J →ₗ[J] J)
    (D : Module.End J (κ → J)) (C : ℕ → Point 2 → Matrix κ κ J)
    {F : Network.Flow.Frame κ} (N : Tuning κ) (z : Spherical.Atlas.Space)
    {w : Family} {n : ℕ} {a : Fin w.1} {g : Sphere}
    (hf : Fit F) (he : F.ends = b.ends) (hp : Slot.Placement F (1/3))
    (c : ℕ → J)

local notation "t₀" => Clip.width F N
local notation "k₀" => (fun j y => sensor z (t₀ j) (t₀ j) y)
local notation "K₀" => (fun j y => test L K (t₀ j) (t₀ j) (c j) z y)
local notation "P₀" => (fun y => Chain.root b L (K y) D y 0 (F := F))
local notation "R₀" => (fun j y => Chain.root b L (K₀ j y) D y (C j y) (F := F))

omit [Fintype κ] in
include hf in
theorem sides (hc : Cut F.protect F.ratio.val w g n a) :
    ∀ᶠ j in atTop, ∀ y, ∀ i : Fin F.ends.count,
      Clip.score (k₀ j y) (if hit y g then down F w g i else up F w g i) =
        Clip.score (k₀ j y) w := by
  filter_upwards [score_eq F N z w,
    eventually_all.mpr fun i => score_eq F N z (down F w g i),
    eventually_all.mpr fun i => score_eq F N z (up F w g i)]
    with j hj hd hu y i
  rw [← hj y]
  cases hh : hit y g
  · rw [ite_eq_right Bool.false_ne_true,← hu i y]
    exact (Clip.false_side hf hc (local_at F N z j y) hh i).1
  rw [ite_eq_left rfl,← hd i y]
  exact (Clip.true_side hf hc (local_at F N z j y) hh i).1

include hf he hp in
theorem root_eventually (hw : Proper F w) :
    ∀ᶠ j in atTop, ∀ y, R₀ j y w =
      Clip.keep J (Clip.score (k₀ j y) w) * P₀ y w +
      Clip.cost (c j) (Clip.score (k₀ j y) w) * L (b.state L D F w) := by
  induction w using (measure (fun v : Family => count v.2)).wf.induction with
  | h w ih =>
    by_cases hv : Plain w
    · refine .of_forall fun j y => ?_
      dsimp only
      rw [Chain.root_plain b L _ D y _ hf hv hw.legal,
        Chain.root_plain b L _ D y _ hf hv hw.legal,b.plain L D hf hw.legal hv,
        test,Clip.test_word _ _ _ _ hv]
      rfl
    obtain ⟨i,g,hc⟩ := any_cut hf hw hv
    have hd := ih _ (count_drop hc) (hc.proper_drop hw.tuned)
    have hu := eventually_all.mpr fun p => ih (up F w g p) (count_right hc _)
      (hc.proper_right hw.tuned hf hp _)
    have hl := eventually_all.mpr fun p => ih (down F w g p) (count_left hc _)
      (hc.proper_left hw.tuned hf hp _)
    filter_upwards [hd,hu,hl,sides N z hf hc] with j hd hu hl hs y
    have hd' := hd y
    rw [Clip.score_drop _ hc] at hd'
    have hb := Clip.split_base b L D hf he hp hw hc
    dsimp only at hb
    rw [Clip.split_root b L _ D (C j y) hf he hp hw hc,
      Clip.split_root b L _ D 0 hf he hp hw hc,hb]
    refine Clip.combine _ _ _ _ _ _ _ _ _ hd' (fun p => ?_)
    cases hh : hit y g
    · have hk := hu p.2 y
      have h := hs y p.2
      rw [hh,ite_eq_right Bool.false_ne_true] at h
      rw [h] at hk
      simp only [Bool.false_eq_true,ite_false,hk,mul_add]
      exact congrArg₂ (· + ·) (mul_left_comm ..) (mul_left_comm ..)
    have hk := hl p.1 y
    have h := hs y p.1
    rw [hh,ite_eq_left rfl] at h
    rw [h] at hk
    simp only [ite_true,hk,add_mul,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture
end
