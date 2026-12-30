module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Bound
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The limit functional of an input on all tables away from its box. It is
linear and it inherits the bound by the prices of separate tables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter Metric MvPolynomial
open Planar.Stress.Fixed (Observable IsBoundedObservable)
open Mobius Mobius.Table
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {R₀ A C : ℝ}

/-- Points at a distance from the box of an input. -/
def beyond (R₀ : ℝ) : Set (Point 2) := {y | 10*R₀ < ‖y‖}

theorem clean_prod {n : ℕ} {T : Fin n → Table} {V : Fin n → Set (Point 2)} (hT : ∀ i, T i ∈ Clean (V i))
    (hV : Pairwise fun i j => Disjoint (V i) (V j)) : ∏ i, T i ∈ Clean (⋃ i, V i) := by
  classical
  have h (J : Finset (Fin n)) : ∏ i ∈ J, T i ∈ Clean (⋃ i ∈ J, V i) := by
    induction J using Finset.induction_on with
    | empty => rw [Finset.prod_empty]; exact clean_one
    | insert i s hi ih =>
      rw [Finset.prod_insert hi,Finset.set_biUnion_insert]
      refine clean_mul (hT i) ih (Set.disjoint_iUnion₂_right.mpr fun j hj => hV fun he => hi (he ▸ hj))
  simpa only [Finset.mem_univ,Set.iUnion_true] using h Finset.univ

/-- Tables in small separate balls beyond the box of the input. -/
structure Apart {n : ℕ} (R₀ : ℝ) (v : Fin n → Point 2) (ρ : Fin n → ℝ) (T : Fin n → Table) : Prop where
  size : ∀ i, 0 < ρ i
  clean : ∀ i, T i ∈ Clean (ball 0 (ρ i))
  separate : ∀ i j, i ≠ j → 10*(ρ i + ρ j) < dist (v i) (v j)
  far : ∀ i, 10*(R₀ + ρ i) < ‖v i‖

theorem Apart.member {n : ℕ} {v : Fin n → Point 2} {ρ : Fin n → ℝ} {T : Fin n → Table} (h : Apart R₀ v ρ T) :
    ∏ i, place (v i) (T i) ∈ Clean (beyond R₀) := by
  have hp (i) : place (v i) (T i) ∈ Clean (ball (v i) (ρ i)) := by
    refine clean_mono ?_ (clean_place (v i) (h.clean i))
    rintro _ ⟨x,hx,rfl⟩
    rw [mem_ball,dist_eq_norm,add_sub_cancel_right]
    exact mem_ball_zero_iff.mp hx
  refine clean_mono (Set.iUnion_subset fun i x hx => ?_) (clean_prod hp fun i j hij => ?_)
  · have h₁ := h.far i
    have h₂ := h.size i
    have h₃ : ‖v i‖ ≤ ‖x‖ + dist x (v i) := by
      rw [dist_eq_norm]
      calc
        ‖v i‖ = ‖x - (x - v i)‖ := by rw [sub_sub_cancel]
        _ ≤ _ := norm_sub_le _ _
    rw [mem_ball] at hx
    change 10*R₀ < ‖x‖
    linarith only [h₁,h₂,h₃,hx]
  · have h₁ := h.separate i j hij
    have h₂ := h.size i
    have h₃ := h.size j
    exact ball_disjoint_ball (by linarith only [h₁,h₂,h₃])

/-- The limit functional of an input. -/
structure Carrier (hν : IsFreeBoundaryState betaChi ν) (m : Mesh ν F p Q R₀) (X : ℕ → Observable)
    (U : Ultrafilter ℕ) (K : ℝ) (L : Table →ₗ[ℝ] ℝ) : Prop where
  size : 1 ≤ K
  limit : ∀ T ∈ Clean (beyond R₀), Tendsto (sampled hν m X T) U (𝓝 (L T))
  bound : ∀ {n : ℕ} {v : Fin n → Point 2} {ρ M : Fin n → ℝ} {T : Fin n → Table}, Apart R₀ v ρ T →
    (∀ i, Priced hν F p Q (T i) (ρ i) (M i)) → |L (∏ i, place (v i) (T i))| ≤ K^(n+1) * ∏ i, M i

theorem exists_carrier (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField F) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν F p) (hR₀ : 0 < R₀) {m : Mesh ν F p Q R₀} {X : ℕ → Observable} (hA : 0 ≤ A)
    (hX : Input m X A) {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop) :
    ∃ K L, Carrier hν m X U K L := by
  obtain ⟨C,hC,hc⟩ := input_bound hν
  have hlin (T S : Table) (a : ℝ) : ∀ᶠ i in (U : Filter ℕ),
      sampled hν m X (T + S) i = sampled hν m X T i + sampled hν m X S i ∧
        sampled hν m X (a • T) i = a * sampled hν m X T i := by
    filter_upwards [hU hX.finite] with i hi
    have hint (T : Table) : Integrable (fun σ => X i σ * m.read hν T i σ) ν.toMeasure := by
      have h := hi.mul (sample_bounded (Equator.Rigid.axialUnit hν (m.spacing i)).val (m.site i) T)
      exact h.integrable _
    constructor
    · unfold sampled
      rw [← integral_add (hint T) (hint S)]
      refine integral_congr_ae (.of_forall fun σ => ?_)
      change X i σ * MvPolynomial.eval _ (T + S) = X i σ * MvPolynomial.eval _ T + X i σ * MvPolynomial.eval _ S
      rw [map_add,mul_add]
    · unfold sampled
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun σ => ?_)
      change X i σ * MvPolynomial.eval _ (a • T) = a * (X i σ * MvPolynomial.eval _ T)
      rw [smul_eval]
      ring
  have hword (s : Finset (Fin 2 × Point 2)) (hs : ∀ v ∈ s, v.2 ∈ beyond R₀)
      (hi : Set.InjOn Prod.snd (s : Set (Fin 2 × Point 2))) : ∃ l, Tendsto (sampled hν m X (word s)) U (𝓝 l) := by
    let e := s.equivFin.symm
    have hw : word s = ∏ i, place (e i).val.2 (MvPolynomial.X ((e i).val.1,(0 : Point 2))) := by
      rw [Table.word,← Finset.prod_attach]
      refine (Equiv.prod_comp e (fun v : s => (MvPolynomial.X v.val : Table))).symm.trans ?_
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [place,push_X,C_1,one_mul,zero_add]
    have hδ : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ (∀ i j, i ≠ j → 10*(δ+δ) < dist (e i).val.2 (e j).val.2) ∧
        ∀ i, 10*(R₀+δ) < ‖(e i).val.2‖ := by
      have h₁ (i j) (hij : i ≠ j) : ∀ᶠ δ : ℝ in 𝓝[>] 0, 10*(δ+δ) < dist (e i).val.2 (e j).val.2 := by
        have hne : (e i).val.2 ≠ (e j).val.2 := fun he =>
          hij (e.injective (Subtype.ext (hi (e i).property (e j).property he)))
        have hc : Continuous fun δ : ℝ => 10*(δ+δ) := by fun_prop
        have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
        exact this.eventually_lt_const (by simpa using hne)
      have h₂ (i) : ∀ᶠ δ : ℝ in 𝓝[>] 0, 10*(R₀+δ) < ‖(e i).val.2‖ := by
        have hc : Continuous fun δ : ℝ => 10*(R₀+δ) := by fun_prop
        have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
        exact this.eventually_lt_const (by rw [add_zero]; exact hs _ (e i).property)
      have h₃ : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i j, i ≠ j → 10*(δ+δ) < dist (e i).val.2 (e j).val.2 := by
        refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
        by_cases hij : i = j
        · exact .of_forall fun _ hne => (hne hij).elim
        exact (h₁ i j hij).mono fun _ h _ => h
      filter_upwards [self_mem_nhdsWithin,h₃,eventually_all.mpr h₂] with δ h₄ h₅ h₆ using ⟨h₄,h₅,h₆⟩
    obtain ⟨δ,hδ,h₁,h₂⟩ := hδ.exists
    have hclean (l : Fin 2) : (MvPolynomial.X (l,(0 : Point 2)) : Table) ∈ Clean (ball 0 δ) := by
      have he : (MvPolynomial.X (l,(0 : Point 2)) : Table) = word {(l,0)} := by
        rw [Table.word,Finset.prod_singleton]
      rw [he]
      exact clean_word (by simpa using hδ) (by simp)
    choose M hM using fun l : Fin 2 => priced hν hS hp hQ hδ (hclean l)
    have hb := hc hQ hR₀ hA hX (fun i => (e i).val.2) (fun _ => δ) (fun i => M (e i).val.1)
      (fun i => MvPolynomial.X ((e i).val.1,(0 : Point 2))) (fun _ => hδ) (fun i => hclean _) h₁ h₂ (fun i => hM _)
      1 one_pos
    rw [← hw] at hb
    let B := C^(s.card+2) * (A * ∏ i, M (e i).val.1) + 1
    have hmem : Set.Icc (-B) B ∈ U.map (sampled hν m X (word s)) := hU (hb.mono fun i h => abs_le.mp h)
    obtain ⟨l,_,hl⟩ := isCompact_iff_ultrafilter_le_nhds'.mp (isCompact_Icc (a := -B) (b := B)) _ hmem
    exact ⟨l,hl⟩
  have hlim (T : Table) (hT : T ∈ Clean (beyond R₀)) : ∃ l, Tendsto (sampled hν m X T) U (𝓝 l) := by
    refine clean_induction (p := fun T => ∃ l, Tendsto (sampled hν m X T) U (𝓝 l)) hT hword ⟨0,?_⟩
      (fun T S ⟨a,ha⟩ ⟨b,hb⟩ => ⟨a+b,?_⟩) (fun a T ⟨b,hb⟩ => ⟨a*b,?_⟩)
    · refine tendsto_const_nhds.congr fun i => ?_
      unfold sampled
      refine (integral_eq_zero_of_ae (.of_forall fun σ => ?_)).symm
      change X i σ * MvPolynomial.eval _ (0 : Table) = 0
      rw [map_zero,mul_zero]
    · exact (ha.add hb).congr' ((hlin T S 0).mono fun i h => h.1.symm)
    · exact (hb.const_mul a).congr' ((hlin T 0 a).mono fun i h => h.2.symm)
  choose l hl using hlim
  let L₀ : Clean (beyond R₀) →ₗ[ℝ] ℝ :=
    { toFun := fun T => l T.val T.property
      map_add' := fun T S => tendsto_nhds_unique (hl _ _)
        (((hl _ T.property).add (hl _ S.property)).congr' ((hlin T.val S.val 0).mono fun i h => h.1.symm))
      map_smul' := fun a T => tendsto_nhds_unique (hl _ _)
        (((hl _ T.property).const_mul a).congr' ((hlin T.val 0 a).mono fun i h => h.2.symm)) }
  obtain ⟨L,hL⟩ := L₀.exists_extend
  have hval (T : Table) (hT : T ∈ Clean (beyond R₀)) : L T = l T hT := LinearMap.congr_fun hL ⟨T,hT⟩
  let K := max 1 (max C (C^2*A))
  have hK : 1 ≤ K := le_max_left _ _
  refine ⟨K,L,hK,fun T hT => by rw [hval T hT]; exact hl T hT,fun {n v ρ M T} h hM => ?_⟩
  have hMn (i) : 0 ≤ M i := (hM i).nonneg hQ (h.size i).le
  have hlimit : Tendsto (sampled hν m X (∏ i, place (v i) (T i))) U (𝓝 (L (∏ i, place (v i) (T i)))) := by
    rw [hval _ h.member]
    exact hl _ _
  refine le_of_forall_pos_le_add fun ε hε => ?_
  refine (le_of_tendsto hlimit.abs (hU (hc hQ hR₀ hA hX v ρ M T h.size h.clean h.separate h.far hM ε hε))).trans ?_
  have h₁ : C^(n+2) * (A * ∏ i, M i) = (C^2*A) * C^n * ∏ i, M i := by ring
  rw [h₁,pow_succ' K n]
  refine add_le_add_left (mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun i _ => hMn i)) _
  exact mul_le_mul ((le_max_right _ _).trans (le_max_right _ _))
    (pow_le_pow_left₀ hC.le ((le_max_left _ _).trans (le_max_right _ _)) n) (by positivity) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
