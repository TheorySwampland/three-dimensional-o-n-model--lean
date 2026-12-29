module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Cotangent.Frame

/-! Read every directional insertion on one finite stationary
algebra. At the root the period identity supplies the derivative
row of zero, so no additional primitive has to be specified. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Cotangent

open Terminal Measured MvPowerSeries
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (read residue)

variable {ι α : Type} [Fintype ι] {F : ι → MvPowerSeries ι ℝ}
    {n M : ℕ} {K D : Table ι (QuotientRing ι F M)}
    {T : Observation ι α} {y : α → QuotientRing ι F M}

def feedback (T : Observation ι α) (y : α → QuotientRing ι F M) : Table ι (QuotientRing ι F M) :=
  fun i j => y (T.shift (T.row j) i)

theorem Transport.at_root (ht : Transport K D) (j : ι) :
    HasRow F M 0 (fun i => ∑ k, K i k * D k j) := by
  have hv : HasRow F M 0 (fun _ => 0) := ⟨0,map_zero _,fun i => by rw [map_zero,map_zero]⟩
  refine hv.modulo (fun k => K k j) fun i => ?_
  rw [zero_add,← ht i j]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Away from the root, insertion is tested before the coordinate change. -/
def Insertion (T : Observation ι α) (K : Table ι (QuotientRing ι F M))
    (y : α → QuotientRing ι F M) : Prop :=
  ∀ z ∉ Set.range T.row, HasRow F M (y z) (fun i => ∑ k, K i k * y (T.shift z k))

theorem Insertion.all (h : Insertion T K y) (ht : Transport K (feedback T y))
    (hr : ∀ j, y (T.row j) = 0) (z : α) :
    HasRow F M (y z) (fun i => ∑ k, K i k * y (T.shift z k)) := by
  by_cases hz : z ∈ Set.range T.row
  · obtain ⟨j,rfl⟩ := hz
    rw [hr]
    exact ht.at_root j
  exact h z hz

def pair (y : α → QuotientRing ι F M) (z : α) := (y z, (0 : QuotientRing ι F M))

omit [Fintype ι] in
theorem pair_apply (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n) (z : α) :
    readPair ψ (pair y z) = (ψ (y z)).val := by
  simp only [readPair,pair,map_zero,Subalgebra.coe_zero,mul_zero,add_zero]

theorem measured (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n) :
    generator T (readPair ψ ∘ pair y) = columns (project ψ (feedback T y)) := by
  apply congrArg columns
  funext j i
  exact pair_apply ψ _

theorem Insertion.equation (h : Insertion T K y) (hz : ∀ i, constantCoeff (F i) = 0)
    (ht : Transport K (feedback T y)) (hc : Coordinates K) (hr : ∀ j, y (T.row j) = 0)
    (hs : ∀ z, (residue F M hz (y z) : ℂ) = T.seed z)
    (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n) (hn : n ≤ M) :
    Equation T (position ψ) (readPair ψ ∘ pair y) := by
  intro z
  simp only [Function.comp_apply,pair_apply]
  exact ⟨(constant_project hz ψ _).trans (hs z),
    hc.contract ψ hz hn (u := fun i => y (T.shift z i)) (h.all ht hr z)⟩

variable [DecidableEq ι]

/-- The same table and the same coordinate derivative work for all jet maps. -/
structure Record (T : Observation ι α) (F : ι → MvPowerSeries ι ℝ)
    (hz : ∀ i, constantCoeff (F i) = 0) (M : ℕ) where
  value : α → QuotientRing ι F M
  mark : Table ι (QuotientRing ι F M)
  root : ∀ i, value (T.row i) = 0
  seed : ∀ z, (residue F M hz (value z) : ℂ) = T.seed z
  initial : ∀ i j, residue F M hz (mark i j) = if i = j then 1 else 0
  coordinates : Coordinates mark
  transport : Transport mark (feedback T value)
  insert : Insertion T mark value

variable {hz : ∀ i, constantCoeff (F i) = 0}

theorem Record.sense (r : Record T F hz M) (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n)
    (hn : n ≤ M) :
    Equation T (position ψ) (readPair ψ ∘ pair r.value) ∧
      Frame ψ (generator T (readPair ψ ∘ pair r.value)) (project ψ r.mark) := by
  refine ⟨r.insert.equation hz r.transport r.coordinates r.root r.seed ψ hn,?_⟩
  rw [measured]
  exact frame ψ hz hn r.initial r.coordinates r.transport

theorem discrete (h : ∀ M, Nonempty (Record T F hz M)) : Discrete F T := by
  intro M
  obtain ⟨r⟩ := h M
  refine ⟨M,le_rfl,pair r.value,fun _ hn ψ => ?_⟩
  exact ⟨(r.sense ψ hn).1,_,(r.sense ψ hn).2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Cotangent
end
