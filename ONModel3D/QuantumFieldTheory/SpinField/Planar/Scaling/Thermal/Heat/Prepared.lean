module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Mixture

/-! The scalar controlling the two-copy term is selected after the
magnetic packet class is fixed. It need not be part of any local
replacement data. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Layer

open Critical Collision Filter NonGaussian
open Reheat (profile)

variable {ν : State} {S : LatticeFamily} {p : RealTest} {u : ℕ → ℕ}
    {t s Δ B E w : ℝ} {T : ℕ → ℝ} {P Q : FieldLaw 2} {N : ℕ} {x : Layer}

/-- Replacement before estimating the magnetic responses. Both
packet errors use the same local centering. Only an integral identity
and the total weight of each magnetic combination are required. -/
structure Prepared (x : Layer) (P : FieldLaw 2) (Δ s : ℝ) (N : ℕ) (B E : ℝ) where
  n : ℕ
  c : Fin n → ℝ
  u : Fin n → ℝ
  X : Fin n → ℝ
  Y : Fin n → ℝ
  K : Fin n → ℝ
  V : ℝ
  first : |x.T - ∑ i, c i * (X i - u i * x.U)| ≤ B * E / 2
  second : |x.H - ∑ i, c i * (Y i - u i * x.A)| ≤ B * E / 2
  table : Mixture P Δ s N (x.A - x.U) V
  packet : ∀ i, Mixture P Δ s N (Y i - X i) (K i)
  size : V ≤ B
  cost : ∑ i, |c i| * (K i + |u i| * V) ≤ B

def Prepared.replace (a : Prepared x P Δ s N B E)
    (hw : ∀ v C, Mixture P Δ s N v C → |v| ≤ C * |w|) :
    Replacement x B w E :=
  ⟨a.n,a.c,a.u,a.X,a.Y,a.K,a.V,a.first,a.second,
    hw _ _ a.table,fun i => hw _ _ (a.packet i),a.size,a.cost⟩

theorem select (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : HeatedLimit ν S p T t u Q P) (hT : Tendsto T atTop atTop)
    (ht : 0 ≤ t) (hg : Relative (profile P)) (hs : 1 ≤ s) (Δ : ℝ) (hn : 1 ≤ N) :
    ∃ w ∈ localClass P Δ N s, ∀ (x : Layer) (B E : ℝ),
      Nonempty (x.Prepared P Δ s N B E) → Nonempty (x.Replacement B w E) := by
  obtain ⟨w,hw,hm⟩ := common_mixture hν hS hp h hT ht hg hs Δ hn
  exact ⟨w,hw,fun _ _ _ ha => ha.map fun a => a.replace hm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Layer
