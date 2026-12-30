module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Continuous
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Limit
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The limit functional follows converging tables. The points of the tables
may move as long as they stay separate and away from the input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open QFTInfra.Foundation QFTInfra.CFT Critical NonGaussian MeasureTheory Filter Metric
open Critical.Interaction (Scales)
open Equator.Rigid (Measured)
open Planar.Stress.Fixed (Observable)
open Mobius Mobius.Table
open Selection.Letter.Packet.Field.Radial
open scoped Topology

variable {Q : FieldLaw 2} {Δ R₀ K : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily}
    {p : RealTest} {m : Mesh ν F p Q R₀} {X : ℕ → Observable} {U : Ultrafilter ℕ} {Λ : Table →ₗ[ℝ] ℝ}

/-- A common radius of small separate balls. -/
theorem exists_apart {n : ℕ} {x : Config 2 n} (hx : Function.Injective x) (hb : ∀ k, x k ∈ beyond R₀) :
    ∃ ρ : ℝ, 0 < ρ ∧ (∀ i j, i ≠ j → 10*(ρ+ρ) < dist (x i) (x j)) ∧ ∀ i, 10*(R₀+ρ) < ‖x i‖ := by
  have h₁ : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ i j, i ≠ j → 10*(ρ+ρ) < dist (x i) (x j) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact .of_forall fun _ hne => (hne hij).elim
    have hc : Continuous fun ρ : ℝ => 10*(ρ+ρ) := by fun_prop
    have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    exact (h.eventually_lt_const (by simpa using fun he => hij (hx he))).mono fun _ h _ => h
  have h₂ : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ i, 10*(R₀+ρ) < ‖x i‖ := by
    refine eventually_all.mpr fun i => ?_
    have hc : Continuous fun ρ : ℝ => 10*(R₀+ρ) := by fun_prop
    have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    exact h.eventually_lt_const (by rw [add_zero]; exact hb i)
  have h₃ : ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0 < ρ := self_mem_nhdsWithin
  obtain ⟨ρ,h₄,h₅,h₆⟩ := (h₃.and (h₁.and h₂)).exists
  exact ⟨ρ,h₄,h₅,h₆⟩

theorem Carrier.monic_tendsto {hν : IsFreeBoundaryState betaChi ν} (hS : IsRawField F) (hp : p ≠ 0)
    (hw : Measured ν F p) (hQ : Q ∈ clusterLaws ν F p) (hs : Scales Q Δ) (s : System Q Δ) (hΔ : 0 ≤ Δ)
    (c : Carrier hν m X U K Λ) {I : Type*} {l : Filter I} {n : ℕ} (i : Fin n → Fin 2) {x : I → Config 2 n}
    {x₀ : Config 2 n} (hx : Tendsto x l (𝓝 x₀)) (hi : Function.Injective x₀) (hb : ∀ k, x₀ k ∈ beyond R₀) :
    Tendsto (fun a => Λ (monic i (x a))) l (𝓝 (Λ (monic i x₀))) := by
  classical
  obtain ⟨ρ,hρ,hsep,hfar⟩ := exists_apart hi hb
  obtain ⟨M,h₀,hM,hh₀,hspin⟩ := spin_shift hν hS hp hw hQ hs s hΔ hρ
  obtain ⟨A,hA,hleg⟩ := leg_priced hν hS hp hQ hρ
  let h (a : I) (k : Fin n) : Point 2 := x a k - x₀ k
  have hh (k) : Tendsto (fun a => h a k) l (𝓝 0) := by
    have := (((continuous_apply k).tendsto x₀).comp hx).sub_const (x₀ k)
    rwa [sub_self] at this
  let D (a : I) (k : Fin n) : Table := MvPolynomial.X (i k,h a k) - MvPolynomial.X (i k,0)
  let W (a : I) (S : Finset (Fin n)) (k : Fin n) : Table := if k ∈ S then D a k else MvPolynomial.X (i k,0)
  let B (a : I) (S : Finset (Fin n)) (k : Fin n) : ℝ := if k ∈ S then M*‖h a k‖^(1/2:ℝ) else A
  have hexp (a : I) : Λ (monic i (x a)) =
      ∑ S ∈ Finset.univ.powerset, Λ (∏ k, place (x₀ k) (W a S k)) := by
    rw [← map_sum]
    congr 1
    have h₁ : monic i (x a) = ∏ k, (place (x₀ k) (D a k) + place (x₀ k) (MvPolynomial.X (i k,0))) := by
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [← map_add,sub_add_cancel,place_leg,sub_add_cancel]
    rw [h₁,Finset.prod_add]
    refine Finset.sum_congr rfl fun S _ => ?_
    have h₂ (k) : place (x₀ k) (W a S k) = if k ∈ S then place (x₀ k) (D a k) else
        place (x₀ k) (MvPolynomial.X (i k,0)) := apply_ite _ _ _ _
    simp only [h₂]
    rw [Finset.prod_ite]
    refine congrArg₂ (· * ·) (Finset.prod_congr ?_ fun _ _ => rfl) (Finset.prod_congr ?_ fun _ _ => rfl)
    · ext k; simp
    · ext k; simp
  have hsmall : ∀ᶠ a in l, ∀ k, ‖h a k‖ ≤ h₀ ∧ ‖h a k‖ < ρ := by
    refine eventually_all.mpr fun k => ?_
    have h₁ := (hh k).norm
    rw [norm_zero] at h₁
    filter_upwards [h₁.eventually_le_const hh₀,h₁.eventually_lt_const hρ] with a h₂ h₃ using ⟨h₂,h₃⟩
  have hbound (S : Finset (Fin n)) : ∀ᶠ a in l, |Λ (∏ k, place (x₀ k) (W a S k))| ≤ K^(n+1) * ∏ k, B a S k := by
    filter_upwards [hsmall] with a ha
    refine c.bound (ρ := fun _ => ρ) ⟨fun _ => hρ,fun k => ?_,hsep,hfar⟩ fun k => ?_
    · unfold W
      split_ifs
      · exact Submodule.sub_mem _ (clean_leg _ (mem_ball_zero_iff.mpr (ha k).2)) (clean_leg _ (mem_ball_self hρ))
      · exact clean_leg _ (mem_ball_self hρ)
    · unfold W B
      split_ifs
      · exact hspin _ _ (ha k).1
      · exact hleg _
  have hzero (S : Finset (Fin n)) (hS : S.Nonempty) : Tendsto (fun a => Λ (∏ k, place (x₀ k) (W a S k))) l (𝓝 0) := by
    have h₁ (k) : Tendsto (fun a => B a S k) l (𝓝 (if k ∈ S then 0 else A)) := by
      unfold B
      split_ifs
      · have h₂ := ((hh k).norm.rpow_const (p := (1/2:ℝ)) (Or.inr (by norm_num))).const_mul M
        rwa [norm_zero,Real.zero_rpow (by norm_num),mul_zero] at h₂
      · exact tendsto_const_nhds
    have h₂ := (tendsto_finsetProd Finset.univ fun k _ => h₁ k).const_mul (K^(n+1))
    obtain ⟨k,hk⟩ := hS
    have hz : (∏ k, if k ∈ S then (0:ℝ) else A) = 0 := Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_left hk)
    rw [hz,mul_zero] at h₂
    exact squeeze_zero_norm' (hbound S) h₂
  have hlim := tendsto_finsetSum (Finset.univ : Finset (Fin n)).powerset
    (f := fun S a => Λ (∏ k, place (x₀ k) (W a S k)))
    (a := fun S => if S = ∅ then Λ (monic i x₀) else 0) (x := l) fun S _ => by
      by_cases hS : S = ∅
      · subst hS
        rw [ite_eq_left rfl]
        refine tendsto_const_nhds.congr fun a => ?_
        congr 1
        refine Finset.prod_congr rfl fun k _ => ?_
        change MvPolynomial.X (i k,x₀ k) = place (x₀ k) (if k ∈ (∅ : Finset (Fin n)) then D a k else MvPolynomial.X (i k,0))
        rw [ite_eq_right (Finset.notMem_empty k),place_leg,zero_add]
      · rw [ite_eq_right hS]
        exact hzero S (Finset.ne_empty_iff_nonempty.mp hS)
  rw [Finset.sum_ite_eq',ite_eq_left (Finset.empty_mem_powerset _)] at hlim
  exact hlim.congr fun a => (hexp a).symm

/-- The functional is continuous along converging tables. -/
theorem Carrier.tendsto {hν : IsFreeBoundaryState betaChi ν} (hS : IsRawField F) (hp : p ≠ 0)
    (hw : Measured ν F p) (hQ : Q ∈ clusterLaws ν F p) (hs : Scales Q Δ) (s : System Q Δ) (hΔ : 0 ≤ Δ)
    (c : Carrier hν m X U K Λ) {I : Type*} {l : Filter I} {T : I → Table} {T₀ : Table} {V : Set (Point 2)}
    (hT : Converges l T T₀ V) (hV : V ⊆ beyond R₀) : Tendsto (fun a => Λ (T a)) l (𝓝 (Λ T₀)) := by
  obtain ⟨J,_,n,i,a,a₀,x,x₀,h₁,h₂,ha,hx,hi,hmem⟩ := hT
  have h₃ := tendsto_finsetSum Finset.univ fun j _ =>
    (ha j).mul (c.monic_tendsto hS hp hw hQ hs s hΔ (i j) (hx j) (hi j) fun k => hV (hmem j k))
  rw [h₂,map_sum]
  simp only [map_smul,smul_eq_mul]
  refine h₃.congr fun q => ?_
  rw [h₁,map_sum]
  simp only [map_smul,smul_eq_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
