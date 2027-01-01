module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Series.Fits
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Series.End
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Register
import Mathlib.Tactic.Linarith

/-! Extract uniform estimates only at eligible depths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Series

open Real Set

structure Orders (F : Readout) (h : ℝ) (k : ℕ) (D σ : ℝ) : Prop where
  hinge : ∀ j < k, Bounds (cost D h σ j) (Bow.hinge F h j)
  branch : ∀ j < k, ∀ i < 2^j, Branch F h k j i (8*cost D h σ j)
  last : ∀ i < 2^k, Last F h k i (cost D h σ k)

variable {F : Readout} {h D E σ τ : ℝ} {k : ℕ}

theorem extract (hf : Rate F) (B : ℕ) :
    ∃ D > (0:ℝ), ∃ σ > (0:ℝ), ∃ ε > (0:ℝ), ∀ (n : ℕ) (e : Bool) (k : ℕ),
    let h := step n e
    h ∈ Ioc 0 ε → 1 ≤ k → h^B/2 ≤ 2*π/(2:ℝ)^k → Orders F h k D σ := by
  obtain ⟨μ,hμ,m,h₁,h₂,h₃,D,hD,σ,hσ,ε,hε,h⟩ := hf _ (tolerance_pos B)
  refine ⟨D,hD,σ,hσ,min ε small,lt_min hε small_pos,?_⟩
  intro n e k
  dsimp only
  intro hh hk hl
  have ht (j : ℕ) (hj : j ≤ k) :=
    let hw := fits (m := m) (show step n e ∈ Ioc 0 small from ⟨hh.1,(le_min_iff.mp hh.2).2⟩)
      hl hj hμ h₁ h₂ h₃
    h n e k j ⟨hh.1,(le_min_iff.mp hh.2).1⟩ hk hj hw.1 hw.2
  exact ⟨fun j hj => (ht j hj.le).1 hj,fun j hj => (ht j hj.le).2.1 hj,
    (ht k le_rfl).2.2 rfl⟩

theorem Orders.inflate (g : Orders F h k E τ) (hh : h ∈ Ioc (0:ℝ) 1)
    (he : 0 < E) (hd : E ≤ D) (hs : σ ≤ τ) :
    Orders F h k D σ := by
  have hl := lift hh he hd hs
  refine ⟨fun j hj => (g.hinge j hj).weaken (hl j),?_,fun i hi =>
    Bounds.weaken (g.last i hi) (hl k)⟩
  intro j hj i hi
  have hu := mul_le_mul_of_nonneg_left (hl j) (by norm_num : (0:ℝ) ≤ 8)
  have ht := g.branch j hj i hi
  exact ⟨ht.outer.weaken hu,ht.inner.weaken hu,ht.ends.weaken hu,ht.center.weaken hu⟩

theorem Orders.bill (g : Orders F h k D σ) (hd : 0 < D) (hh : 0 < h) (hs : 0 < σ)
    (he : ∀ i < 2^k, Terminal.End F h k i E)
    (ha : ∀ j < k, Bounds (cost D h σ j) (link F h j)) :
    Bill F h k (fun j => 8*cost D h σ j) (cost D h σ)
      (D / factor σ * h^(1+σ)) E (cost D h σ k) :=
  ⟨g.branch,ha,hinges hd hh hs g.hinge,
    fun i hi => ⟨(he i hi).outer,(he i hi).inner,g.last i hi⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Series
end
