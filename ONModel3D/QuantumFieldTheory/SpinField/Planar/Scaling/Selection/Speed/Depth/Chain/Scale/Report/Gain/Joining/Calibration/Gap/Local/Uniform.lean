module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Local.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu.Stationary

/-! The inverse bound is uniform over the original input ball.
Only the size of the neighbourhood around each actual vector depends
on the signal chosen after the parent width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Local

open Filter Critical Network Network.Flow Finset
open Network.Flow.Slot (Mass scale)
open Network.Eliminate (low)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Letter.Period.Magnetic.Report (Replacement)
open Acceleration Acceleration.Menu
open scoped Topology Classical

variable {κ A : Type} [Fintype κ] [Fintype A] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u σ : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {η : Wide} (X : High.Supply κ Q Δ p d u η)
    {R : Replacement X.F u Δ σ} {β w j n : ℕ} {r ε H : ℝ}
local notation "E" => Mass X.F u

theorem uniform (hs : Size X.F r j n)
    (hl : ∀ c, R.leg c R.base = X.F.ends.unit.val^(-Δ) • Slot.point η (X.h.centerLeg X.c c))
    {M k : ℕ → ℕ} (hm : Tendsto (fun i => (width (M i):ℝ)) atTop atTop)
    (hk : Tendsto k atTop atTop) (mark : Fin 2 → A → ℝ) (ε H : ℝ) :
    ∃ C ≥ (1:ℝ), ∀ᶠ i in atTop, ∀ (Y : A → E) (hY : Bounded R mark ε H Y),
      ∀ᶠ v in 𝓝 ((constant X hY).vector j n 0 (k i)),
        Responds X (constant X hY) r (M i) j n 0 (k i) v C (probeCost R mark ε j n (k i)*C) := by
  by_contra hb
  have bad (i : ℕ) : ∃ e ≥ i, ∃ (Y : A → E) (hY : Bounded R mark ε H Y),
      ¬ ∀ᶠ v in 𝓝 ((constant X hY).vector j n 0 (k e)),
        Responds X (constant X hY) r (M e) j n 0 (k e) v (i+1)
          (probeCost R mark ε j n (k e)*(i+1)) := by
    by_contra h
    apply hb
    refine ⟨i+1,le_add_of_nonneg_left (Nat.cast_nonneg _),?_⟩
    filter_upwards [eventually_ge_atTop i] with e he Y hY
    exact of_not_not fun hh => h ⟨e,he,Y,hY,hh⟩
  choose g hg Y hY hbad using bad
  have ht : Tendsto g atTop atTop := tendsto_atTop_mono hg tendsto_id
  let s := sequence X Y hY
  have hv : s.Leg X.h X.c := hl
  obtain ⟨C,hC,h⟩ := responses X s hs hv (M := M ∘ g) (hm.comp ht)
    (tendsto_id (α := ℕ) (x := atTop)) (hk.comp ht)
  obtain ⟨i,hi,hi'⟩ := (h.and ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop C)).exists
  have he := hi'.trans (le_add_of_nonneg_right zero_le_one)
  apply hbad i
  filter_upwards [hi] with v h'
  let D := probeCost R mark ε j n (k (g i))
  have hd := cost_constant X (hY i) X.h r (M (g i)) j n (k (g i))
  obtain ⟨P,hP,hQ,hx⟩ := h' D hd
  exact ⟨P,hP.trans he,fun z => (hQ z).trans
    (mul_le_mul_of_nonneg_left he ((norm_nonneg _).trans (hd z))),hx⟩

theorem local_box (hβ : X.F.period = width β) (hs : Size X.F (scale X.F w).val j n)
    (hl : ∀ c, R.leg c R.base = X.F.ends.unit.val^(-Δ) • Slot.point η (X.h.centerLeg X.c c))
    (mark : Fin 2 → A → ℝ) (ε H : ℝ) :
    ∃ C ≥ (1:ℝ), ∃ D : ℕ → ℝ, ∀ᶠ a in atTop, w < a ∧ n < a ∧
      ∀ (Y : A → E) (hY : Bounded R mark ε H Y),
      ∀ᶠ v in 𝓝 ((constant X hY).vector j n 0 (a-n)),
        Responds X (constant X hY) (scale X.F w).val (level X β (a-w)) j n 0
          (a-n) v C (D a) := by
  obtain ⟨C,hC,h⟩ := uniform X hs hl (M := fun a => level X β (a-w))
    ((level_limit X hβ).comp (tendsto_sub_atTop_nat w)) (tendsto_sub_atTop_nat n) mark ε H
  refine ⟨C,hC,fun a => probeCost R mark ε j n (a-n)*C,?_⟩
  filter_upwards [h,eventually_gt_atTop w,eventually_gt_atTop n] with a ha hw hn
  exact ⟨hw,hn,ha⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Local
end
