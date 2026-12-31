module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Dyadic.Shape
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Surface.Value
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A superlinear bound on signed local charges, uniform on a
bounded number of separated circle supports, suffices for all the
individual limits used in the angular table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Dyadic

open Filter MeasureTheory Set
open scoped ENNReal Topology

variable {R t s : ℝ} {n k : ℕ}

open Refined.Section (Axis Allowed)
variable {c d : ℂ} {i j : ℂ × ℝ} {K : Finset (ℂ × ℝ)}

open Metric
open Refined.Section (Bound charge)
open Refined.Cell (envelope)

variable {κ C γ : ℝ} {E U A B : Set ℂ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {x Ω : H}

structure Small (n : ℕ) (s R : ℝ) (U A B : Set ℂ) : Prop where
  open₀ : IsOpen U
  open₁ : IsOpen A
  open₂ : IsOpen B
  inside : U ∪ A ∪ B ⊆ ball 0 6
  left : Disjoint U A
  right : Disjoint U B
  far : ∀ z ∈ A, ∀ v ∈ B, 3*s/8 ≤ dist z v
  size : ∀ z ∈ U ∪ A ∪ B, ∀ v ∈ U ∪ A ∪ B, dist z v ≤ 40*s
  circles : ∃ K, Supports K s R n U A B

def cost (C γ s : ℝ) : ℝ := C * s^γ * s

def Decay (M : Set ℂ → VonNeumannAlgebra H) (x Ω : H) : Prop :=
  ∀ n : ℕ, ∀ R : ℝ, 12 ≤ R → ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ U A B, Small n s R U A B → |charge M x Ω U A B| ≤ cost C γ s

theorem small (hK : Original (envelope κ) E K) (hk : κ ∈ Ioo (1:ℝ) 2)
    (hc : Spaced K s) (hs : 0 < s) (hl : s ≤ 1) (hR : 12 ≤ R)
    (hr : ∀ i ∈ K, ‖i.1‖ ≤ R ∧ i.2 ≤ R)
    (h : Section.Cut (envelope κ) E (2*s) s U A B) : Small (K.card+36) s R U A B := by
  refine ⟨h.open₀,h.open₁,h.open₂,h.inside.trans ?_,h.left,h.right,?_,?_,
    supports hK hk hc hs hl hR hr h⟩
  · apply ball_subset_ball
    unfold Cell.chartRadius
    linarith only [hk.2]
  · intro z hz v hv
    refine le_trans ?_ (h.far z hz v hv)
    rw [Section.distance,min_eq_right (by linarith only [hs])]
    linarith
  intro z hz v hv
  refine (h.small z hz v hv).trans ?_
  rw [Section.size,max_eq_left (by linarith only [hs])]
  linarith

theorem summable (ht : 0 < t) (hγ : 0 < γ) (C : ℝ) :
    Summable (fun n => cost C γ (step t (n+1)) / min (step t n) (step t (n+1))) := by
  have hu : (0:ℝ) ≤ 1/2 := by norm_num
  have he := summable_geometric_of_lt_one (Real.rpow_nonneg hu γ)
    (Real.rpow_lt_one hu (by norm_num) hγ)
  refine (he.mul_left (C*(t/2)^γ)).congr fun n => ?_
  have hi : step t (n+1) ≤ step t n := by rw [half]; linarith only [pos ht n]
  have hd : step t (n+1) = (t/2)*(1/2)^n := by
    rw [step,pow_succ,div_pow,one_pow]
    field_simp
  rw [cost,min_eq_right hi,mul_div_cancel_right₀ _ (pos ht _).ne',
    hd,Real.mul_rpow (by positivity) (by positivity),← Real.rpow_natCast_mul hu,mul_comm (n:ℝ),
    Real.rpow_mul_natCast hu,mul_assoc]

theorem budget (h : Decay M x Ω) (ht : 0 < t) (hk : κ ∈ Ioo (1:ℝ) 2)
    (hK : Original (envelope κ) E K) (he : ∀ᶠ n in atTop, Spaced K (step t (n+1))) :
    Surface.Budget M x Ω κ (step t) E := by
  obtain ⟨R,hR,hr⟩ := bounded K
  obtain ⟨C,γ,hc,hγ,hh⟩ := h (K.card+36) R hR
  refine ⟨fun n => cost C γ (step t (n+1)),summable ht hγ C,?_⟩
  have hu := (tends ht).comp (tendsto_add_atTop_nat 1)
  filter_upwards [he,hu.eventually hh,hu.eventually
    (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one))] with n hn hf hl
  have hs := pos ht (n+1)
  have hi : step t n = 2*step t (n+1) := by rw [half]; ring
  rw [hi]
  refine ⟨le_rfl,by linarith only [hs],by unfold cost; positivity,?_⟩
  exact fun _ _ _ hc => hf _ _ _ (small hK hk hn hs (le_of_lt hl) hR hr hc)

theorem regular (h : Decay M x Ω) (hk : κ ∈ Ioo (1:ℝ) 2) :
    ∃ t ∈ Ioo (1:ℝ) 2, Surface.Regular M x Ω κ (step t) ∧
      Surface.Budget M x Ω κ (step t) (Physical.arc 0 0 κ) := by
  let Y := insert (Physical.arc 0 0 κ) {E | ∃ n : ℕ, Surface.endpoint κ n E}
  have hy : Y.Countable := (Surface.countable κ).insert _
  obtain ⟨t,ht,he⟩ := initial (Transverse.Circles.ball 0 (Cell.chart_pos hk)) hy (by
    intro E hE
    rcases mem_insert_iff.mp hE with rfl|⟨_,hh⟩
    · exact Transverse.Circles.arc hk _ _
    exact hh.circles hk)
  have ht' := zero_lt_one.trans ht.1
  have hb (E : Set ℂ) (hE : E ∈ Y) : Surface.Budget M x Ω κ (step t) E := by
    obtain ⟨K,hK,hc⟩ := he E hE
    exact budget h ht' hk hK hc
  exact ⟨t,ht,⟨tends ht',fun n _ E hE => hb E (.inr ⟨n,hE⟩)⟩,hb _ (.inl rfl)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Dyadic
