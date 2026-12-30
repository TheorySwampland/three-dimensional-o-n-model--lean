module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Relative.Family.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Relative.Motion
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Relative.Balance
import UniqueCFT.Analysis.Modular.Generation.Motion

/-! The modular group of a finite family of vectors. Each pair of vectors
is embedded in the table with its own relative modular group. The rows of
the table then give the chain rule for the cocycles of three vectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Relative

open ContinuousLinearMap
open UniqueCFT.Modular
open UniqueCFT.Geometry.Wedge (Motion conjugate mem_conjugate)

namespace Family

variable {ι H K K₂ : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    {M : VonNeumannAlgebra H} {v : ι → H}

private def place (ι H : Type*) [Fintype ι] [DecidableEq ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (p : ι × ι) : H →L[ℂ] PiLp 2 fun _ : ι × ι => H :=
  (PiLp.continuousLinearEquiv 2 ℂ fun _ : ι × ι => H).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.single ℂ (fun _ : ι × ι => H) p

private theorem place_apply (p q : ι × ι) (x : H) : place ι H p x q = if q = p then x else 0 := by
  change (Pi.single p x : ι × ι → H) q = _
  rw [Pi.single_apply]

private theorem place_adjoint (p : ι × ι) (z : PiLp 2 fun _ : ι × ι => H) :
    adjoint (place ι H p) z = z p := by
  refine ext_inner_right ℂ fun y => ?_
  rw [adjoint_inner_left, PiLp.inner_apply, Finset.sum_eq_single p]
  · rw [place_apply, ite_eq_left rfl]
  · intro q _ hq
    rw [place_apply, ite_eq_right hq, inner_zero_right]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The table realized as a square-summable direct sum. -/
@[no_expose] def grid (ι H : Type*) [Fintype ι] [DecidableEq ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] : Grid ι H (PiLp 2 fun _ : ι × ι => H) where
  put i k := place ι H (i,k)
  take_put i k j l x := by
    rw [place_adjoint, place_apply]
    simp only [Prod.mk.injEq]
  total z := by
    rw [← Fintype.sum_prod_type' (f := fun i k => place ι H (i,k) (adjoint (place ι H (i,k)) z))]
    ext p
    change PiLp.proj 2 (𝕜 := ℂ) (fun _ : ι × ι => H) p _ = z p
    rw [map_sum]
    change ∑ q : ι × ι, place ι H q (adjoint (place ι H q) z) p = z p
    simp only [place_adjoint, place_apply, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

namespace Grid

variable (S : Grid ι H K) (h : ∀ i, Cyclic M (v i)) (h' : ∀ i, Cyclic M.commutant (v i))

/-- The standard subspace of the family. -/
def space : StandardSubspace K := standard (S.cyclic h) (S.cyclic' h')

/-- The modular group of the family. -/
def flow (t : ℝ) : Motion K := unitary (S.space h h') t

/-- A pair of old copies placed in the table. -/
def embed (S₂ : Slot H K₂) (e : Fin 2 → ι) : K₂ →L[ℂ] K :=
  ∑ i, ∑ k, S.put (e i) (e k) ∘L adjoint (S₂.put i k)

theorem embed_put (S₂ : Slot H K₂) (e : Fin 2 → ι) (i k : Fin 2) (x : H) :
    S.embed S₂ e (S₂.put i k x) = S.put (e i) (e k) x := by
  simp only [embed, sum_apply, comp_apply, S₂.take_put]
  fin_cases i <;> fin_cases k <;> simp

private theorem embed_take (S₂ : Slot H K₂) (e : Fin 2 → ι) (i k : Fin 2) (z : K) :
    adjoint (S₂.put i k) (adjoint (S.embed S₂ e) z) = adjoint (S.put (e i) (e k)) z := by
  refine ext_inner_right ℂ fun x => ?_
  rw [adjoint_inner_left, adjoint_inner_left, S.embed_put, adjoint_inner_left]

private theorem slot_eq (S₂ : Slot H K₂) {z w : K₂}
    (hz : ∀ i k, adjoint (S₂.put i k) z = adjoint (S₂.put i k) w) : z = w := by
  rw [← S₂.total z, ← S₂.total w]
  simp only [hz]

/-- The modular group of a pair inside the family. -/
theorem embed_flow (S₂ : Slot H K₂) (e : Fin 2 → ι) {ψ Ω : H}
    (r : Regular M ψ Ω) (h₀ : v (e 0) = ψ) (h₁ : v (e 1) = Ω) (t : ℝ) (z : K₂) :
    S.embed S₂ e (S₂.flow r t z) = S.flow h h' t (S.embed S₂ e z) := by
  have hv (k : Fin 2) : v (e k) = if k = 0 then ψ else Ω := by
    fin_cases k
    · exact h₀
    · exact h₁
  have hp : ∀ z ∈ localSpace (S₂.rows M) (S₂.pair ψ Ω),
      S.embed S₂ e z ∈ localSpace (S.rows M) (S.diagonal v) := by
    intro z hz
    refine closure_minimal ?_ ((localSpace (S.rows M) (S.diagonal v)).isClosed.preimage
      (S.embed S₂ e).continuous) hz
    rintro _ ⟨T,hT,ha,rfl⟩
    let T' : K →L[ℂ] K := ∑ i, ∑ k, S.left (e i) (e k) (S₂.entry T i k)
    have hm : T' ∈ S.rows M := sum_mem fun i _ => sum_mem fun k _ => S.left_mem (S₂.entry_mem hT i k) _ _
    have hs : IsSelfAdjoint T' := by
      have hen (i k : Fin 2) : star (S₂.entry T i k) = S₂.entry T k i := by
        have hT' : adjoint T = T := ha
        rw [star_eq_adjoint]
        simp only [Slot.entry, adjoint_comp, adjoint_adjoint, comp_assoc, hT']
      dsimp only [T']
      rw [IsSelfAdjoint]
      simp only [star_sum, S.star_left, hen]
      exact Finset.sum_comm
    have he : S.embed S₂ e (T (S₂.pair ψ Ω)) = T' (S.diagonal v) := by
      dsimp only [T', Slot.pair]
      simp only [Fin.sum_univ_two, map_add, S₂.entry_put hT, S.embed_put, add_apply,
        S.left_diagonal, hv, Fin.isValue, ite_true, one_ne_zero, ite_false]
      abel
    change S.embed S₂ e (T (S₂.pair ψ Ω)) ∈ localSpace (S.rows M) (S.diagonal v)
    rw [he]
    exact selfAdjoint_mem hm hs _
  have ht : ∀ z ∈ localSpace (S.rows M) (S.diagonal v),
      (adjoint (S.embed S₂ e) z : K₂) ∈ localSpace (S₂.rows M) (S₂.pair ψ Ω) := by
    intro z hz
    refine closure_minimal ?_ ((localSpace (S₂.rows M) (S₂.pair ψ Ω)).isClosed.preimage
      (adjoint (S.embed S₂ e)).continuous) hz
    rintro _ ⟨T,hT,ha,rfl⟩
    let o := e 0
    let T' : K₂ →L[ℂ] K₂ := ∑ i, ∑ k, S₂.left i k (S.entry o T (e i) (e k))
    have hm : T' ∈ S₂.rows M :=
      sum_mem fun i _ => sum_mem fun k _ => S₂.left_mem (S.entry_mem o hT _ _) i k
    have hs : IsSelfAdjoint T' := by
      have hen (i k : ι) : star (S.entry o T i k) = S.entry o T k i := by
        have hT' : adjoint T = T := ha
        rw [star_eq_adjoint]
        simp only [entry, adjoint_comp, adjoint_adjoint, comp_assoc, hT']
      dsimp only [T']
      rw [IsSelfAdjoint]
      simp only [star_sum, S₂.star_left, hen]
      exact Finset.sum_comm
    have he : (adjoint (S.embed S₂ e) (T (S.diagonal v)) : K₂) = T' (S₂.pair ψ Ω) := by
      refine slot_eq S₂ fun i k => ?_
      rw [S.embed_take]
      dsimp only [T', diagonal]
      simp only [map_sum, S.entry_put o hT, S.take_put, sum_apply, S₂.left_pair, S₂.take_put,
        ite_and, Finset.sum_ite_eq, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.mem_univ,
        ite_true, hv]
    change (adjoint (S.embed S₂ e) (T (S.diagonal v)) : K₂) ∈ localSpace (S₂.rows M) (S₂.pair ψ Ω)
    rw [he]
    exact selfAdjoint_mem hm hs _
  exact motion_of_graph_pair (S₂.space r) (S.space h h') (S.embed S₂ e) (S.embed S₂ e)
    (fun _ _ => lift hp) (fun _ _ => lift ht) t z

/-- The cocycle of two vectors serves every third vector. -/
theorem chain (S₂ : Slot H K₂) {a b : H} (r : Regular M a b) (t : ℝ) :
    ∃ w ∈ M, (∀ x, S₂.part r 0 1 t x = w (motion (standard r.last r.last') t x)) ∧
      ∀ ψ (ra : Regular M a ψ) (rb : Regular M b ψ) x,
        S₂.part ra 0 1 t x = w (S₂.part rb 0 1 t x) := by
  obtain ⟨w,hw,hc⟩ := S₂.exists_cocycle r t
  have h₁ (x : H) : S₂.part r 0 1 t x = w (motion (standard r.last r.last') t x) := by
    rw [hc 1, S₂.part_last r]
  refine ⟨w,hw,h₁,fun ψ ra rb x => ?_⟩
  let u : Fin 3 → H := ![a,b,ψ]
  have hu : ∀ i, Cyclic M (u i) := Fin.forall_fin_succ.mpr ⟨r.first,Fin.forall_fin_succ.mpr
    ⟨r.last,Fin.forall_fin_succ.mpr ⟨ra.last,fun i => i.elim0⟩⟩⟩
  have hu' : ∀ i, Cyclic M.commutant (u i) := Fin.forall_fin_succ.mpr ⟨r.first',
    Fin.forall_fin_succ.mpr ⟨r.last',Fin.forall_fin_succ.mpr ⟨ra.last',fun i => i.elim0⟩⟩⟩
  let S := grid (Fin 3) H
  let U := S.flow hu hu' t
  let T := U.conjStarAlgEquiv (S.left 0 1 1)
  have hT : T ∈ S.rows M := by
    have he : conjugate U (S.rows M) = S.rows M := automorphism (S.cyclic hu) (S.cyclic' hu') t
    rw [← he, mem_conjugate, StarAlgEquiv.symm_apply_apply]
    exact S.left_mem (one_mem _) 0 1
  let z := S.entry 0 T 0 1
  have hU (k : Fin 3) (x : H) : U (S.put 0 k x) = T (U (S.put 1 k x)) := by
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, LinearIsometryEquiv.symm_apply_apply,
      S.left_put, ite_eq_left rfl]
    rfl
  have hp {i k : Fin 3} {ψ Ω : H} (s : Regular M ψ Ω) (h₀ : u i = ψ) (h₁ : u k = Ω)
      (j l : Fin 2) (x : H) : U (S.put (![i,k] j) (![i,k] l) x) =
        S.put (![i,k] j) (![i,k] l) (S₂.part s j l t x) := by
    have hh := S.embed_flow hu hu' S₂ ![i,k] s h₀ h₁ t (S₂.put j l x)
    rw [S₂.flow_put, S.embed_put, S.embed_put] at hh
    exact hh.symm
  have hz (k : Fin 3) (x y : H) (he : S.put 0 k x = T (S.put 1 k y)) : x = z y := by
    rw [S.entry_put 0 hT] at he
    have ha := congrArg (adjoint (S.put 0 k)) he
    simp only [map_sum, S.take_put, and_true, ite_true, Finset.sum_ite_eq, Finset.mem_univ] at ha
    exact ha
  have e₁ (x : H) : S₂.part r 0 1 t x = z (S₂.part r 1 1 t x) := by
    refine hz 1 _ _ ?_
    have a₀ := hp (i := 0) (k := 1) r rfl rfl 0 1 x
    have a₁ := hp (i := 0) (k := 1) r rfl rfl 1 1 x
    change U (S.put 0 1 x) = S.put 0 1 _ at a₀
    change U (S.put 1 1 x) = S.put 1 1 _ at a₁
    rw [← a₀, ← a₁]
    exact hU 1 x
  have e₂ (x : H) : S₂.part ra 0 1 t x = z (S₂.part rb 0 1 t x) := by
    refine hz 2 _ _ ?_
    have a₀ := hp (i := 0) (k := 2) ra rfl rfl 0 1 x
    have a₁ := hp (i := 1) (k := 2) rb rfl rfl 0 1 x
    change U (S.put 0 2 x) = S.put 0 2 _ at a₀
    change U (S.put 1 2 x) = S.put 1 2 _ at a₁
    rw [← a₀, ← a₁]
    exact hU 2 x
  have e₃ (y : H) : w y = z y := by
    have hy := S₂.part_neg r 1 1 t y
    have hx := (hc 1 (S₂.part r 1 1 (-t) y)).symm.trans (e₁ _)
    rwa [hy] at hx
  rw [e₂, e₃]

end Grid
end Family
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Relative
