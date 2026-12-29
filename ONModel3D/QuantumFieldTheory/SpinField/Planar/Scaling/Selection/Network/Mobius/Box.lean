module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Infinity.Update
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Heated
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The product of tables in separate boxes. Its price is bounded by the
product of the prices, with one constant factor for each box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter Metric
open Stress (position)
open Stress.Fixed (Observable IsBoundedObservable prediction prediction_nonneg)
open Stress.Fixed.Construction (WallGate.heatedPinning)
open Equator.Rigid (axialUnit)
open Collision (cell)
open scoped Topology

namespace Table

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {ρ M R : ℝ} {S T : Table} {n : ℕ} {U : Set (Point 2)}

/-- Translate a table. -/
def place (v : Point 2) : Table →ₐ[ℝ] Table := push (fun x => x + v) fun _ => 1

theorem clean_place (v : Point 2) (hT : T ∈ Clean U) : place v T ∈ Clean ((fun x => x + v) '' U) :=
  clean_push _ (add_left_injective v).injOn hT

theorem position_sub (b : Spacing) (x y : Site) :
    position b (x - y) = position b x - position b y := by
  funext i
  simp only [position,Pi.sub_apply,Int.cast_sub]
  ring

/-- The same lattices seen from a translated origin at another radius. -/
def Mesh.shift (m : Mesh ν F p Q R) (v : Point 2) (ρ : ℝ) (hρ : 0 ≤ ρ) : Mesh ν F p Q ρ where
  spacing := m.spacing
  radius i := ⌊ρ / (m.spacing i).val⌋₊
  site i y := m.site i (y + v) - cell (m.spacing i) v
  vanishing := m.vanishing
  law := m.law
  scale := by
    refine (tendsto_const_nhds (x := ρ)).congr_dist ?_
    refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) m.vanishing
    have hi := (m.spacing i).property
    have h₁ := mul_le_mul_of_nonneg_left (Nat.floor_le (div_nonneg hρ hi.le)) hi.le
    have h₂ := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one (ρ / (m.spacing i).val)) hi
    rw [mul_div_cancel₀ ρ hi.ne'] at h₁ h₂
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith only [h₁,h₂,hi]
  tracks y _ := by
    have h := (m.tracks (y+v) (Set.mem_univ _)).sub (tracks_cell m.vanishing _ v (Set.mem_univ v))
    rw [add_sub_cancel_right] at h
    exact h.congr fun i => (position_sub _ _ _).symm

theorem read_shift (hν : IsFreeBoundaryState betaChi ν) (m : Mesh ν F p Q R) (v : Point 2)
    (hρ : 0 ≤ ρ) (T : Table) (i : ℕ) :
    m.read hν (place v T) i = fun σ => (m.shift v ρ hρ).read hν T i
      (QFTInfra.Lattice.MaximalCorrelation.translate (cell (m.spacing i) v) σ) := by
  funext σ
  change sample _ _ (push _ _ T) σ = sample _ _ T (σ ∘ fun x => cell (m.spacing i) v + x)
  rw [sample_push,sample_comp]
  refine congrArg (fun π => sample _ π T σ) (funext fun y => ?_)
  exact (add_sub_cancel (cell (m.spacing i) v) (m.site i (y+v))).symm

/-- Tables in separate boxes have a common price. The constant counts
the boxes and does not depend on their sizes. -/
theorem product (hν : IsFreeBoundaryState betaChi ν) : ∃ C : ℝ, 0 < C ∧
    ∀ {F : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}, Q ∈ clusterLaws ν F p →
      ∀ {n : ℕ} (v : Fin n → Point 2) (ρ M : Fin n → ℝ) (T : Fin n → Table) {R : ℝ},
        0 < R → (∀ i, 0 < ρ i) → (∀ i, T i ∈ Clean (ball 0 (ρ i))) →
        (∀ i j, i ≠ j → 10*(ρ i + ρ j) < dist (v i) (v j)) →
        (∀ i, ‖v i‖ + 4*ρ i < R) → (∀ i, Priced hν F p Q (T i) (ρ i) (M i)) →
        Priced hν F p Q (∏ i, place (v i) (T i)) R (C^n * ∏ i, M i) := by
  obtain ⟨C,hC,hc⟩ := WallGate.heatedPinning Current.bounded_twist
  refine ⟨C,hC,?_⟩
  intro F p Q hQ n v ρ M T R hR hρ hT hv hR' h m ε hε
  let μ (i : Fin n) : Mesh ν F p Q (ρ i) := m.shift (v i) (ρ i) (hρ i).le
  let c (k : ℕ) (i : Fin n) : Site := cell (m.spacing k) (v i)
  have hM (i) : 0 ≤ M i := (h i).nonneg hQ (hρ i).le
  have hread (k : ℕ) : m.read hν (∏ i, place (v i) (T i)) k =
      Stress.Fixed.Construction.boxWord (c k) fun i => (μ i).read hν (T i) k := by
    funext σ
    have hp : m.read hν (∏ i, place (v i) (T i)) k σ =
        ∏ i, m.read hν (place (v i) (T i)) k σ := map_prod (MvPolynomial.eval _) _ _
    rw [hp]
    exact Finset.prod_congr rfl fun i _ =>
      congrFun (read_shift hν m (v i) (hρ i).le (T i) k) σ
  have hcont : Tendsto (fun δ : ℝ => C^n * ∏ i, (M i + δ)) (𝓝[>] 0) (𝓝 (C^n * ∏ i, M i)) := by
    have hd : Continuous fun δ : ℝ => C^n * ∏ i, (M i + δ) := by fun_prop
    have := (hd.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa only [add_zero] using this
  obtain ⟨δ,hδ,hδ'⟩ := ((hcont.eventually_le_const
    (show C^n * ∏ i, M i < C^n * (∏ i, M i) + ε by linarith only [hε])).and self_mem_nhdsWithin).exists
  have hcenter (i) : Tendsto (fun k => position (m.spacing k) (c k i)) atTop (𝓝 (v i)) :=
    tracks_cell m.vanishing _ _ (Set.mem_univ (v i))
  have hnorm (b : Spacing) (x : Site) : ‖position b x‖ = b.val * ‖x‖ :=
    norm_sample_site b x
  have hsep : ∀ᶠ k in atTop, Stress.Fixed.Gap.Compact.ApartAt (c k) fun i => (μ i).radius k := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact .of_forall fun _ hne => (hne hij).elim
    have h₁ := (((μ i).scale.add (μ j).scale).const_mul 10).eventually_lt
      ((hcenter i).sub (hcenter j)).norm ((dist_eq_norm (v i) (v j)) ▸ hv i j hij)
    filter_upwards [h₁] with k hk _
    rw [← position_sub,hnorm] at hk
    rw [dist_eq_norm]
    have hk' : (m.spacing k).val * (10 * ((μ i).radius k + (μ j).radius k)) <
        (m.spacing k).val * ‖c k i - c k j‖ := by
      refine lt_of_eq_of_lt ?_ hk
      change _ = 10 * ((m.spacing k).val * _ + (m.spacing k).val * _)
      ring
    exact (mul_lt_mul_iff_right₀ (m.spacing k).property).mp hk'
  have hfit : ∀ᶠ k in atTop, ∀ i, StatisticalMechanics.move (c k i) (box (4 * (μ i).radius k)) ⊆
      box (m.radius k - 1) := by
    refine eventually_all.mpr fun i => ?_
    have h₁ : Tendsto (fun k => ‖position (m.spacing k) (c k i)‖ +
        4 * ((m.spacing k).val * ((μ i).radius k : ℝ)) + (m.spacing k).val) atTop
          (𝓝 (‖v i‖ + 4*ρ i + 0)) :=
      ((hcenter i).norm.add ((μ i).scale.const_mul 4)).add m.vanishing
    rw [add_zero] at h₁
    filter_upwards [h₁.eventually_lt m.scale (hR' i)] with k hk
    have hp := (m.spacing k).property
    rw [hnorm] at hk
    have hk' : ‖c k i‖ + 4 * ((μ i).radius k : ℝ) + 1 < m.radius k := by
      refine (mul_lt_mul_iff_right₀ hp).mp (lt_of_eq_of_lt ?_ hk)
      ring
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
    have hy' := mem_box_norm.mp hy
    rw [Nat.cast_mul,Nat.cast_ofNat] at hy'
    have hr : 1 ≤ m.radius k := by
      have : (0:ℝ) < m.radius k := lt_of_le_of_lt (by positivity) hk'
      exact_mod_cast this
    apply mem_box_norm.mpr
    rw [Nat.cast_sub hr,Nat.cast_one]
    refine (norm_add_le (c k i) y).trans ?_
    linarith only [hy',hk']
  filter_upwards [eventually_all.mpr fun i => h i (μ i) δ hδ',
    eventually_all.mpr fun i => (μ i).inside (hν := hν) (hT i),
    eventually_all.mpr fun i => (μ i).positive (hρ i),m.positive hR,hsep,hfit]
      with k hk hin hr hr' hs hf
  rw [hread]
  refine (Stress.Fixed.Gap.Infinity.product_price hs hr hr' hf hC
    (fun i => (hc betaChi Threshold.betaChi_pos.le le_rfl _ (hr i)).1)
    (fun i => sample_bounded _ _ _) hin).trans (le_trans ?_ hδ)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Finset.prod_le_prod₀ (fun i _ => prediction_nonneg _ _) fun i _ => hk i

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius
end
