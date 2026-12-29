module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Cotangent.Row

/-! A calibrated derivative matrix need only be the identity on
stationary displacements. Independent normal directions remain in
the period equation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Cotangent

open Terminal Measured MvPowerSeries
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing realForm)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (read residue residue_read)

variable {ι : Type} [Fintype ι] {F : ι → MvPowerSeries ι ℝ}
    {n M : ℕ} {K D : Table ι (QuotientRing ι F M)}
    (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n)

def Coordinates (K : Table ι (QuotientRing ι F M)) : Prop :=
  ∀ j, HasRow F M (read F M (X j)) (fun i => K i j)

def Transport (K D : Table ι (QuotientRing ι F M)) : Prop :=
  ∀ i j, (∑ k, read F M (pderiv i (F k)) * K k j) = ∑ k, K i k * D k j

theorem Coordinates.velocity (h : Coordinates K)
    (hz : ∀ i, constantCoeff (F i) = 0) (hn : n ≤ M) :
    columns (project ψ K) (fun i => euler n (position ψ i)) =
      fun i => euler n (position ψ i) := by
  funext j
  rw [columns_apply]
  refine Eq.trans ?_ ((h j).evaluate hz ψ hn).symm
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem Coordinates.contract (h : Coordinates K)
    (hz : ∀ i, constantCoeff (F i) = 0) (hn : n ≤ M)
    {x : QuotientRing ι F M} {u : ι → QuotientRing ι F M}
    (hx : HasRow F M x (fun i => ∑ j, K i j * u j)) :
    euler n (ψ x).val = ∑ i, (ψ (u i)).val * euler n (position ψ i) := by
  let φ := (realForm n).val.comp ψ
  rw [hx.evaluate hz ψ hn]
  change (∑ i, φ (∑ j, K i j * u j) * euler n (position ψ i)) = _
  simp only [map_sum,map_mul,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he : euler n (position ψ j) = ∑ i, (ψ (K i j)).val * euler n (position ψ i) :=
    (h j).evaluate hz ψ hn
  conv_rhs => rw [he,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm (φ (K i j)),mul_assoc]
  rfl

theorem Transport.period (h : Transport K D) (j : ι) :
    ∑ i, Axis.derivative ψ j i • project ψ K i = columns (project ψ D) (project ψ K j) := by
  let φ := (realForm n).val.comp ψ
  funext k
  rw [columns_apply,Finset.sum_apply]
  have he := congrArg φ (h j k)
  simp only [map_sum,map_mul] at he
  exact he

variable [DecidableEq ι]

theorem frame (hz : ∀ i, constantCoeff (F i) = 0) (hn : n ≤ M)
    (h₀ : ∀ i j, residue F M hz (K i j) = if i = j then 1 else 0)
    (hc : Coordinates K) (ht : Transport K D) :
    Frame ψ (columns (project ψ D)) (project ψ K) := by
  refine ⟨fun j i => ?_,ht.period ψ,hc.velocity ψ hz hn⟩
  rw [project,constant_project hz,h₀]
  split <;> simp

theorem of_modulo (hz : ∀ i, constantCoeff (F i) = 0)
    (hd : ∀ i j, constantCoeff (pderiv j (F i)) = 0)
    (h : ∀ j, ∃ a : ι → QuotientRing ι F M, ∀ i,
      K i j = (if i = j then 1 else 0) + ∑ k, a k * read F M (pderiv i (F k))) :
    Coordinates K ∧ ∀ i j, residue F M hz (K i j) = if i = j then 1 else 0 := by
  choose a ha using h
  refine ⟨fun j => (HasRow.coordinate j).modulo (a j) (ha j),fun i j => ?_⟩
  rw [ha]
  simp only [map_add,map_sum,map_mul,residue_read,hd,mul_zero,Finset.sum_const_zero,add_zero]
  split <;> simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Cotangent
end
