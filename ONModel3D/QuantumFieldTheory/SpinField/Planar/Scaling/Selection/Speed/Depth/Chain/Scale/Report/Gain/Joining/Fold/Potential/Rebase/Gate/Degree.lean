module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Rebase.Gate.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Rebase.Panel.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Rebase.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Estimate.Field
import Mathlib.Tactic.Positivity
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction.Operator
import Mathlib.Tactic.Ring

/-! Recover every retained coefficient from the actual projected column and control its high moments on the insertion box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Rebase.Gate

open Filter Finset MeasureTheory NonGaussian Reference Asymptotics
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Critical
open Meet (window PositiveScale depth)
open Meet.Reading (positive Hilbert)
open Chain.Scale.Report.Gain.Carrier.Balance (display)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Chain.Scale.Report.Gain.Carrier.Spin.Run (chain)
open Selection.Letter.Packet.Field (Model)
open Actual.Jet (Fields Laws)
open Actual.Residual (slice slot after)
open Actual.Overlap (Setting)
open Actual.Overlap.Neighbor (Position)
open Real (exp)
open scoped Classical Topology

local notation "Time" => ℕ × ℤ

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {m : ℕ} {Q : FieldLaw 2} {Δ : ℝ} {v : Model Q Δ m A}
    {g l : Filter ℕ} {w y : ℕ → ℝ} {Z : ℕ → Letters A} {D : Detector A X}
    {κ : ℝ} {hκ : 0 < κ} {r : Route A (Recovery.Letter.Word A m)} {f : ℕ → Update.Layers A}
    {S j : ℕ → ℕ} {χ : ∀ s, ℕ → X → Reverse.Row A (S s)}
    (p : Profile v g w Z D hκ r f S χ)

open Actual.Polynomial (Converges)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Perturb.Pick (evaluate)
open Actual.Update.Power (Form)
open Residual (scale_slice time_limit)

open Actual.Reverse (normAt Test normAt_mono)
open Actual.Overlap.Neighbor (reset)
open Meet.Green (discount)
open Chain.Scale.Report.Gain.Carrier.Balance (NormLE)
open WordJet PowerSeries
open Center (observe)
open Panel (sumWord)
open Adjacent.Evaluation (field)
variable [FiniteDimensional ℝ X] {I : Type} [Fintype I] {B : OrthonormalBasis I ℝ X}
    (d : Directions p B) {n k : ℕ} {x : ℕ → X} {a u b : ℕ}
    {z : Time → Letters A} {hz : ∀ s, Lower (z s) κ}

section

def value (i : I) (s : ℕ) (x : X) (u : ℕ) :=
  Cell.value hκ p.lower (d.V i) s x (p.R s) u

omit [FiniteDimensional ℝ X] in
theorem whole_value (i : I) (s : ℕ) (x : X) (u k : ℕ) :
    observe (positive (p.lower s (p.R s)) hκ) u (field (d.V i) s (p.R s) (k+1) x) =
      sumWord (value p d i s x u) k := by
  funext a
  have he := Adjacent.Evaluation.field_sum (observe (positive (p.lower s (p.R s)) hκ) u)
    (fun x j => d.V i s x j (p.R s)) (Nat.succ_pos k) x a
  exact he.symm

set_option maxHeartbeats 1700000 in
theorem physical (h : Position l g y p.R j z p.q (reset y x))
    (hz : ∀ s, Lower (z s) κ) (i : I) (k : ℕ) :
    ∀ᶠ s in l, ∀ u,
      observe (positive (hz (s,0)) hκ) u
        (summed (z (s,0)) (mark p (d.V i) j x y (k+1) (s,0))) =
          y s^8 • sumWord (value p d i (j s) (x s) u) k := by
  filter_upwards [center h.scale (h.letters 1 one_pos),h.small,h.scale.pos,
    h.tends.eventually (Adjacent.Estimate.read_sum p d (k+1))]
    with s hl hx hp hs u
  have hi : slot p.R j (s,0) = p.R (j s) := by simp [slot]
  rw [hi] at hl
  have hw (Q : Letters A) (he : Q = p.q (j s) (p.R (j s))) (hQ : Lower Q κ) :
      observe (positive hQ hκ) u (summed Q (mark p (d.V i) j x y (k+1) (s,0))) =
          y s^8 • sumWord (value p d i (j s) (x s) u) k := by
    subst Q
    have he' := hs i _ hx (p.R (j s)) (by omega) (y s^8)
    rw [reset,smul_inv_smul₀ (pow_pos hp _).ne'] at he'
    rw [mark,Placement.field,hi]
    erw [he',map_smul,whole_value]
  exact hw _ hl (hz (s,0))

end

section

open Chain.Scale.Report.Gain.Carrier.Tier (lp_smul)
open Chain.Scale.Report.Gain.Carrier.Transport (expand_memLp)

section

open Actual.Overlap.Interpolation (whole)

omit [FiniteDimensional ℝ X] in
theorem single (i : I) (n k : ℕ) (hk : 2 ≤ k) :
    ∃ C > (0:ℝ), ∀ᶠ s in g, ∀ x, ‖x‖ ≤ 1 → ∀ u,
      normAt (Z s) (2*k) (fun z => coeff n (value p d i s x u z)) ≤ C := by
  obtain ⟨e,he,ht⟩ := (d.solved i).forward n k hk
  obtain ⟨C,hC,h⟩ := ht 1 one_pos
  refine ⟨C,hC,?_⟩
  filter_upwards [h,p.geometry.positions] with s hs hp x hx u
  have hu := hs x hx (p.R s) (by omega)
  rw [sub_self,Meet.Green.discount] at hu
  simp only [Int.natAbs_zero,Nat.cast_zero,mul_zero,Real.exp_zero,mul_one] at hu
  have hz : p.q s (p.R s) = Z s := congrArg Z hp
  rw [← hz]
  simp only [value,Cell.value,coeff_mk]
  exact Cell.observe_bound _ (by omega) (Cell.field_bound (by omega) he hu) u

omit [FiniteDimensional ℝ X] in
theorem high (i : I) (n k : ℕ) (hk : 2 ≤ k) :
    ∃ C > (0:ℝ), ∀ᶠ s in g, ∀ x, ‖x‖ ≤ 1 → ∀ u, ∀ j ≤ n,
      normAt (Z s) (2*k) (fun z => coeff j (value p d i s x u z)) ≤ C := by
  choose L hL ht using fun j => single p d i j k hk
  have hl := sum_nonneg (s := range (n+1)) fun j _ => (hL j).le
  refine ⟨1+∑ j ∈ range (n+1), L j,add_pos_of_pos_of_nonneg one_pos hl,?_⟩
  filter_upwards [(eventually_all_finset (range (n+1))).mpr fun j _ => ht j]
    with s hs x hx u j hj
  have hj' := mem_range_succ_iff.mpr hj
  exact (hs j hj' x hx u).trans ((single_le_sum (f := L) (fun j _ => (hL j).le) hj').trans
    (le_add_of_nonneg_left zero_le_one))

omit [FiniteDimensional ℝ X] in
theorem sum_price (i : I) (n k : ℕ) (hk : 2 ≤ k) :
    ∃ C > (0:ℝ), ∀ᶠ s in g, ∀ x, ‖x‖ ≤ 1 → ∀ u,
      normAt (Z s) (2*k) (sumWord (value p d i s x u) n) ≤ C := by
  obtain ⟨C,hC,ht⟩ := high p d i n k hk
  refine ⟨Panel.count n*C,mul_pos (Panel.count_pos n) hC,?_⟩
  filter_upwards [ht] with s hs x hx u
  let f (j : ℕ) (z : Recovery.Letter.Word A u) := coeff j (value p d i s x u z)
  have he : sumWord (value p d i s x u) n = ∑ j ∈ range (n+1), f j := by
    funext z
    rw [Finset.sum_apply]
    rfl
  have ha (j : ℕ) (hj : j ∈ range (n+1)) :
      NormLE (Z s) (2*k) C ((Hilbert.tests (Z s)).expand (box u) (f j)) :=
    ⟨expand_memLp ..,hs x hx u _ (mem_range_succ_iff.mp hj)⟩
  have hu := NormLE.sum (range (n+1)) (by omega) ha
  rw [card_range] at hu
  rw [normAt,he,← Meet.Correction.expand_apply,map_sum]
  simp only [Meet.Correction.expand_apply]
  exact hu.2

end

section

open Actual.Residual (absorb_nat)
variable {α : ℕ → ℝ} {c : ℝ} {M : ℕ}

theorem rescale (i : I) (s n u : ℕ) (x : X) (c : ℝ) :
    (fun z => coeff n (value p d i s (c • x) u z)) =
      c^n • (fun z => coeff n (value p d i s x u z)) := by
  let r := Classical.choice (Word.Arm.sampling X n)
  have h := Perturb.Pick.form r ((d.solved i).graded s n (p.R s)).1
  funext z
  simp only [value,Cell.value,coeff_mk,h.scale,map_smul,Pi.smul_apply]

theorem degree (i : I) (n : ℕ) (ha : PositiveScale l α) (hj : Tendsto j l g) (hc : 0 < c) :
    ∀ᶠ s in l, ∀ x, ‖x‖ ≤ c*α s → ∀ u, ∀ a ≤ n,
      normAt (Z (j s)) 2 (fun z => coeff a (value p d i (j s) x u z)) ≤
        (α s)⁻¹*(c*α s)^a := by
  obtain ⟨C,hC,h⟩ := high p d i n 2 le_rfl
  filter_upwards [hj.eventually h,ha.pos,absorb_nat ha (by decide : 0 < 1) C]
    with s hs hp ht x hx u a he
  have hi : C ≤ (α s)⁻¹ := by rw [← one_div, le_div_iff₀ hp];simpa only [pow_zero,pow_one] using ht
  let y := (c*α s)⁻¹ • x
  have hr := mul_pos hc hp
  have h₁ : ‖y‖ ≤ 1 := by
    unfold y
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le,inv_mul_le_iff₀ hr,mul_one]
    exact hx
  let f := fun z => coeff a (value p d i (j s) y u z)
  have hf : Chain.Scale.Report.Gain.Carrier.Balance.NormLE (Z (j s)) 2 (α s)⁻¹
      ((Hilbert.tests (Z (j s))).expand (box u) f) :=
    ⟨expand_memLp ..,((normAt_mono _ (by decide : 2 ≤ 2*2) _).trans
      (hs y h₁ u a he)).trans hi⟩
  have hw := rescale p d i (j s) a u y (c*α s)
  rw [show (c*α s) • y = x from smul_inv_smul₀ hr.ne' x] at hw
  rw [hw,normAt,← Meet.Correction.expand_apply,map_smul,Meet.Correction.expand_apply,
    mul_comm (α s)⁻¹]
  exact (lp_smul hf _).2.trans_eq (by rw [abs_of_pos (pow_pos hr _)])

omit [FiniteDimensional ℝ X] in
theorem clipped (i : I) (n M : ℕ) (ha : PositiveScale l α) (hj : Tendsto j l g) :
    ∀ᶠ s in l, ∀ x, ‖x‖ ≤ 1 → ∀ u,
      let F := sumWord (value p d i (j s) x u) n
      normAt (Z (j s)) 2 (F-Panel.trim (α s) F) ≤ α s^M := by
  obtain ⟨C,_,h⟩ := sum_price p d i n (M+2) (by omega)
  filter_upwards [hj.eventually h,Panel.small_cut (A := A) (D := C) ha M] with s h hs x hx u
  exact hs (by rw [Nat.mul_comm (M+2) 2];exact h x hx u)

end

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Rebase.Gate
end
