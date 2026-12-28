module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Marker
public import UniqueCFT.Analysis.Rigidity.Arc.Formal
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! A scalar limit criterion for reciprocal pairings. Only the constant
matrix and the tested defects have limits. Neither boundedness of the
other entries nor a common convergent subsequence of them is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter

open Module Filter MvPowerSeries UniqueCFT.Rigidity.Arc
open _root_.UniqueCFT.Rigidity.Arc.Formal
open scoped Topology

variable {ι : Type} [Fintype ι] {F : ι → MvPowerSeries ι ℂ} {B : ι → ι → ℂ}

def Limits (F : ι → MvPowerSeries ι ℂ) (B : ι → ι → ℂ) : Prop :=
  ∀ N : ℕ, ∃ g : ℕ → ι → ι → MvPowerSeries ι ℂ,
    (∀ i j, Tendsto (fun s => constantCoeff (g s i j)) atTop (𝓝 (B i j))) ∧
    ∀ n ≤ N, ∀ φ : MvPowerSeries ι ℂ →ₐ[ℂ] Jet ℂ n, IsLocalHom φ →
      (∀ i, φ (F i) = 0) → ∀ i j, ∀ L : Dual ℂ (Jet ℂ n),
      Tendsto (fun s => L (φ (skewDerivative (g s) F i j))) atTop (𝓝 0)

private abbrev Test (F : ι → MvPowerSeries ι ℂ) :=
  Σ e : Equation F, Dual ℂ (Jet ℂ (degree e))

private def test (t : Test F) : (Index ι → ℂ) →ₗ[ℂ] ℂ :=
  t.2.comp (equation (fun i j => pderiv j (F i)) t.1)

private def prescribed (B : ι → ι → ℂ) (t : Test F) : ℂ :=
  t.2 (target B t.1)

private theorem limits_test (h : Limits F B) (s : Finset (Test F)) :
    ∃ x : ℕ → Index ι → ℂ, ∀ t ∈ s, Tendsto (fun n => test t (x n)) atTop
      (𝓝 (prescribed B t)) := by
  classical
  obtain ⟨g,hg,ht⟩ := h (s.sup fun t => degree t.1)
  let x := fun (n : ℕ) (p : Index ι) => coeff p.2.2 (g n p.1 p.2.1)
  refine ⟨x,?_⟩
  rintro ⟨e,L⟩ he
  cases e with
  | base i j =>
    change Dual ℂ (Jet ℂ 0) at L
    change Tendsto (fun n => L (algebraMap ℂ (Jet ℂ 0) (constantCoeff (g n i j)))) atTop
      (𝓝 (L (algebraMap ℂ (Jet ℂ 0) (B i j))))
    have hc (z : ℂ) : L (algebraMap ℂ (Jet ℂ 0) z) = z * L 1 := by
      rw [Algebra.algebraMap_eq_smul_one,map_smul,smul_eq_mul]
    simpa only [hc] using (hg i j).mul_const (L 1)
  | test n φ hl hf i j =>
    have hn : n ≤ s.sup fun t => degree t.1 := Finset.le_sup (f := fun t : Test F => degree t.1) he
    simp only [test,LinearMap.comp_apply,test_apply,prescribed,target,map_zero]
    exact ht n hn φ hl hf i j L

private theorem finite_solution (h : Limits F B) (s : Finset (Test F)) :
    ∃ x : Index ι → ℂ, ∀ t ∈ s, test t x = prescribed B t := by
  classical
  obtain ⟨x,hx⟩ := limits_test h s
  let T := LinearMap.pi fun t : ↥s => test t.val
  let y := fun t : ↥s => prescribed B t.val
  have ht : Tendsto (fun n => T (x n)) atTop (𝓝 y) :=
    tendsto_pi_nhds.mpr fun t => hx _ t.property
  have hm : y ∈ LinearMap.range T :=
    (LinearMap.range T).isClosed_of_finiteDimensional.mem_of_tendsto ht
      (Eventually.of_forall fun n => ⟨x n,rfl⟩)
  obtain ⟨v,hv⟩ := hm
  exact ⟨v,fun t he => congrFun hv ⟨t,he⟩⟩

/-- One matrix works on the full family of local jets. -/
theorem Limits.pairing (h : Limits F B) : FormalPairingTest F B := by
  let D := fun i j => pderiv j (F i)
  have hf (t : Test F) : ∃ s : Finset (Index ι), ∀ x : Index ι → ℂ,
      (∀ i ∈ s, x i = 0) → test t x = 0 := by
    obtain ⟨s,hs⟩ := Formal.finite D t.1
    exact ⟨s,fun x hx => (congrArg t.2 (hs x hx)).trans (map_zero _)⟩
  obtain ⟨x,hx⟩ := linear_compact (V := fun _ : Test F => ℂ) test (prescribed B)
    hf (finite_solution h)
  have he (e : Equation F) : equation D e x = target B e := by
    apply sub_eq_zero.mp
    apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
    intro L
    rw [map_sub]
    exact sub_eq_zero.mpr (hx ⟨e,L⟩)
  intro N
  refine ⟨fun i j => entry i j x,?_,?_⟩
  · intro i j
    apply (algebraMap ℂ (Jet ℂ 0)).injective
    exact he (.base i j)
  intro n _ φ hl hφ i j
  have ha := he (.test n φ hl hφ i j)
  rw [test_apply] at ha
  exact ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter
end
