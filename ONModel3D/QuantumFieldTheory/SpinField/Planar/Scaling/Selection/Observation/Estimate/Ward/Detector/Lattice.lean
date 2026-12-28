module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Detector.Position
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Force

/-! # Actual lattice spin channels in an arbitrary ordinary report table -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Detector

open Critical NonGaussian MeasureTheory Filter Stress.Fixed

open Construction Construction.Mesh
open Construction.Posterior (output)
open Construction.Mesh.Chain (Jet translation)
open Construction.Mesh.Chain.Detector (joint)
open Response.Probe (FiniteMoment)
open QFTInfra.Foundation
open scoped Classical

variable {I : Type} {n : ℕ} {μ : Grid.Law} {T : Grid.Table I}
    {x : Fin n → Site} {l : Fin n → Fin 2} {a : Spacing} {J : Jet}

def marks (I : Type) (l : Fin n → Fin 2) : Fin n ↪ (I ⊕ Fin n) × Fin 2 :=
  ⟨fun k => (Sum.inr k,l k),fun _ _ h => Sum.inr.inj (congrArg Prod.fst h)⟩

def point (a : Spacing) (z : Site) : Point 2 := fun j => a.val * (z j:ℝ)

def site (z : Site) (j : Fin 2) : Observable := fun ω => (ω z).val j

def increment (a : Spacing) (z : Site) (b : Fin 3) (j : Fin 2) : Observable :=
  fun ω => (2*a.val)⁻¹ *
    (site (z + Pi.single b 1) j ω - site (z + Pi.single b (-1)) j ω)

def marked (T : Grid.Table I) (a : Spacing) (x : Fin n → Site) : Grid.Table (I ⊕ Fin n) where
  root := Sum.inl T.root
  pos := Sum.elim T.pos (fun k => point a (x k))
  signal u := Sum.elim (fun i => T.signal (i,u.2)) (fun k => site (x k) u.2) u.1
  velocity i b j := Sum.elim (fun u => T.velocity u b j)
    (fun k => if b.1 = 0 then increment a (x k) b.2 j else 0) i

theorem continuous_site (z : Site) (j : Fin 2) : Continuous (site z j) :=
  (EuclideanSpace.proj j).continuous.comp (StatisticalMechanics.PhaseDiagram.continuous_spin 2 z)

theorem marked_moment (hT : FiniteMoment μ T) (a : Spacing) (x : Fin n → Site) :
    FiniteMoment μ (marked T a x) := by
  constructor
  · rintro ⟨i|k,j⟩
    · exact hT.signal (i,j)
    exact Response.Probe.of_continuous (continuous_site (x k) j)
  rintro (i|k) b j
  · exact hT.velocity i b j
  by_cases h : b.1 = 0
  · simp only [marked,Sum.elim_inr,ite_eq_left h]
    exact Response.Probe.of_continuous (continuous_const.mul
      ((continuous_site _ j).sub (continuous_site _ j)))
  simp only [marked,Sum.elim_inr,ite_eq_right h]
  exact Posterior.Window.const μ 0

theorem translate_change (y : I → Point 2)
    (V : I → Chain.Label → Fin 2 → SpinConfiguration 2 → ℝ) (u : I × Fin 2)
    {v : Point 2} (hv : J (y u.1) = translation v) (ω : SpinConfiguration 2) :
    Chain.Detector.change y J V u ω = ∑ b, v b * V u.1 (0,b) u.2 ω := by
  rw [Chain.Detector.change,Fintype.sum_prod_type,Fin.sum_univ_two]
  simp [hv,Chain.value,Chain.globalProbe,translation,Chain.probe]

theorem marked_change (T : Grid.Table I) (l : Fin n → Fin 2) (k : Fin n)
    (hv : J (point a (x k)) = translation (point a (x k))) (ω : SpinConfiguration 2) :
    Chain.Detector.change (marked T a x).pos J (marked T a x).velocity (marks I l k) ω =
      ∑ b, point a (x k) b * increment a (x k) b (l k) ω :=
  translate_change _ _ _ hv ω

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Detector
end
