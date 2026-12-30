module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Spread
import Mathlib.Tactic.Ring

/-! The mean over a grid of subcells is carried by one block of letters
to the mean over the next grid. The new function is the prediction, from
the next wall, of the sum of all old copies in one subcell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open MeasureTheory Reference Finset NonGaussian
open Critical Stress.Fixed
open Meet
open Meet.Reading (Hilbert)
open Recovery.Layer.Band.Tree (combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Report (Law)
open scoped Classical RealInnerProductSpace

local notation "Ω" => SpinConfiguration 2
local notation "θ" => StatisticalMechanics.shift (N := 2)

variable {A : Type} [Fintype A] {U U' : Sensor Ω A} {ν : ProbabilityMeasure Ω} {ℓ s r m t : ℕ}

/-- The centers of the subcells of one letter cell. -/
def grid (t m : ℕ) : Finset Site := (box m).image fun e => t • e

/-- All copies of one function at the centers of the subcells. -/
def gather (t m : ℕ) (X : Ω → ℝ) (σ : Ω) : ℝ := ∑ e ∈ box m, X (θ (t • e) σ)

theorem gather_bounded (t m : ℕ) {X : Ω → ℝ} (hX : IsBoundedObservable X) :
    IsBoundedObservable (gather t m X) := bounded_sum _ fun _ _ => shift_bounded hX _

private theorem scale_injective (ht : 0 < t) : Function.Injective fun e : Site => t • e := by
  intro e e' h
  funext k
  have := congrFun h k
  simp only [Pi.smul_apply,nsmul_eq_mul] at this
  exact mul_left_cancel₀ (by exact_mod_cast ht.ne') this

theorem spread_grid (ht : 0 < t) (X : Ω → ℝ) (σ : Ω) :
    spread (grid t m) X σ = ((box m).card:ℝ)⁻¹*gather t m X σ := by
  rw [spread,grid,card_image_of_injective _ (scale_injective ht),
    sum_image fun _ _ _ _ h => scale_injective ht h]
  rfl

theorem grid_box (h : t*m ≤ ℓ) : grid t m ⊆ box ℓ := by
  intro x hx
  obtain ⟨e,he,rfl⟩ := mem_image.mp hx
  rw [mem_box_norm]
  have h₁ : ‖t • e‖ ≤ t*‖e‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k => ?_
    rw [Pi.smul_apply,nsmul_eq_mul,norm_mul,Int.norm_natCast]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm e k) (Nat.cast_nonneg _)
  refine h₁.trans ((mul_le_mul_of_nonneg_left (mem_box_norm.mp he) (Nat.cast_nonneg _)).trans ?_)
  exact_mod_cast h

theorem sum_grid (ht : 0 < t) (hw : 0 < r) (X : Ω → ℝ) (σ : Ω) :
    ∑ e ∈ box m, spread (grid t m) X (θ (r • e) σ) = spread (grid r m) (gather t m X) σ := by
  rw [spread_grid hw]
  simp only [spread_grid ht,← mul_sum]
  rfl

variable [MeasurableSpace A] [MeasurableSingletonClass A] {q p : Letters A} {F : Hilbert q}

/-- The private change after one block. -/
def nextChange (U U' : Sensor Ω A) (K : Channel (width m) A) (c : Law A) (ℓ ℓ' r' t : ℕ)
    (X : Ω → ℝ) (V : Ω → A → ℝ) (σ : Ω) (a : A) : ℝ :=
  gibbsAverage (box (ℓ'-1)) (fun τ => outward U K (fun u => θ (width ℓ • u)) V τ a) σ+
    spreadChange U' c ℓ' r' (grid (width ℓ) m) (gather t m X) σ a

theorem Reads.cell [Nonempty A] {K : Channel (width m) A} {X : Ω → ℝ} {V : Ω → A → ℝ}
    {s' r' : ℕ} (ht : 0 < t) (hF : Reads U ν F (spread (grid t m) X) V)
    (hX : IsBoundedObservable X) (hV : ∀ a, IsBoundedObservable fun σ => V σ a)
    (hz : ∀ σ, ∑ a, V σ a = 0) (hg : IsGibbsState betaChi ν)
    (hc : Mixing.Interior K) (hq : Homogeneous q) (hpos : ∀ S x, 0 < entries q S x)
    (hk : K.push q = p) (hU : Coarse U K U')
    (hT : ∀ v, MeasurePreserving (θ v) ν.toMeasure ν.toMeasure)
    (hT' : ∀ u σ i, U.read (θ (width ℓ • u) σ) i = U.read σ (u+i))
    (hU' : Inner U' (combine m ℓ) s') (hr : 2*r' ≤ s') (hr₀ : 0 < r') (hs : s' ≤ combine m ℓ)
    (c : Law A) (hO : ∀ a, IsBoundedObservable fun σ => outward U K (fun u => θ (width ℓ • u)) V σ a) :
    Reads U' ν (Carrier.advance hq hpos hk F)
      (spread (grid (width ℓ) m) (fromWall r' (gather t m X)))
      (nextChange U U' K c ℓ (combine m ℓ) r' t X V) := by
  let ℓ' := combine m ℓ
  have hS := spread_bounded (grid t m) hX
  obtain ⟨B₁,hB₁⟩ := hS.2
  choose B₂ hB₂ using fun a => (hV a).2
  have hin : Inputs (spread (grid t m) X) V (max B₁ (∑ a, |B₂ a|)) :=
    ⟨hS.1,fun a => (hV a).1,fun σ => (hB₁ σ).trans (le_max_left _ _),
      fun σ a => ((hB₂ a σ).trans (le_abs_self _)).trans ((single_le_sum
        (f := fun a => |B₂ a|) (fun _ _ => abs_nonneg _) (mem_univ a)).trans (le_max_right _ _)),hz⟩
  have h₁ := hF.push hin hc hq hpos hk hU (T := fun u => θ (width ℓ • u)) (fun u => hT _) hT'
  have he : (fun σ => ∑ e ∈ box m, spread (grid t m) X (θ (width ℓ • e) σ)) =
      spread (grid (width ℓ) m) (gather t m X) :=
    funext fun σ => sum_grid ht (width_pos ℓ) X σ
  rw [he] at h₁
  have hY := gather_bounded t m hX
  have hS' := spread_bounded (grid (width ℓ) m) hY
  have h₂ := h₁.average_change hg hS' hO (hU'.own hs (by omega))
  have hD : grid (width ℓ) m ⊆ box ℓ' := grid_box (by
    unfold ℓ' combine
    rw [Nat.mul_comm]
    exact Nat.le_add_right _ _)
  have h₃ := Reads.wall_spread (q := p) hg hU' hr hr₀ hs c hY hD
  have h₄ := h₂.change h₃ ⟨hS',fun a => (hO a).gibbsAverage _⟩
    ⟨(spread_bounded _ (hY.gibbsAverage _)).sub hS',
      fun a => spreadChange_bounded U' c ℓ' r' _ hY a⟩
  refine (congrArg (fun Z => Reads U' ν (Carrier.advance hq hpos hk F) Z _) ?_).mp h₄
  funext σ
  rw [add_sub_cancel]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
end
