module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Approximation.Map.Radial.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Approximation.Map.Trim.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Volume.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Smooth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Turn

/-!
# Radial vectors of separated magnetic tuples

Only the separated tuples contribute. Their coefficients remove the
lattice normalization once per leg. The same table can be read on the
inner side of a sphere or after reflecting and inverting its support.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Mode

open Critical NonGaussian MeasureTheory Filter Scaling
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open Insertion.Radial
open scoped Topology InnerProductSpace Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ A C ε δ ρ t : ℝ}
    {F G : Point 2 → Point 2} {φ ψ : Point 2 → ℝ}
    {n : ℕ → ℕ} {m k r d : ℕ}

abbrev Hilbert (K : Kernel 2) (Δ : ℝ) := Space (magneticExtension K) Δ

abbrev low (K : Kernel 2) (Δ : ℝ) := Band (magneticExtension K) Δ 24

def locate (r : ℕ) (x : Fin m → ↥(shell r)) : Config 2 m :=
  fun i => position (mesh r) (x i).val

def point (K : Kernel 2) (Δ : ℝ) (F : Point 2 → Point 2) (φ : Point 2 → ℝ)
    (l : Fin m → Fin 2) (x : Config 2 m) : Hilbert K Δ :=
  (∏ i, φ (x i)) • state (magneticExtension K) Δ l (F ∘ x)

def coefficient (z : Spacing → Spacing) (P : Monomial r)
    (x : Fin P.degree → ↥(shell r)) : ℝ :=
  (∏ i, P.weight i (x i).val) / (z (mesh r)).val ^ P.degree

def row (K : Kernel 2) (Δ : ℝ) (F : Point 2 → Point 2) (φ : Point 2 → ℝ)
    (z : Spacing → Spacing) (δ : ℝ) (P : Monomial r) : Hilbert K Δ :=
  ∑ x with Spaced δ x, coefficient z P x • point K Δ F φ P.color (locate r x)

def table (K : Kernel 2) (Δ : ℝ) (F : Point 2 → Point 2) (φ : Point 2 → ℝ)
    (z : Spacing → Spacing) (δ : ℝ) (P : Poly r) : Hilbert K Δ :=
  ∑ i, P.coeff i • row K Δ F φ z δ (P.term i)

def Model (K : Kernel 2) (F : Point 2 → Point 2) (φ : Point 2 → ℝ) : Prop :=
  Transport.Placement K F φ ∧ ∀ x ∈ Transport.region, F x ≠ 0 ∧ radius (F x) < 1

def Domain (x : Config 2 m) : Prop :=
  Function.Injective x ∧ ∀ i, x i ∈ Transport.region

theorem domain_locate (hr : 0 < r) (hδ : 0 < δ) {x : Fin m → ↥(shell r)} (hx : Spaced δ x) :
    Domain (locate r x) := by
  refine ⟨?_, fun i => Transport.shell_region hr (x i).property⟩
  intro i j he
  by_contra hn
  have hh : 0 < dist (locate r x i) (locate r x j) := by
    change 0 < dist (position (mesh r) (x i).val) (position (mesh r) (x j).val)
    rw [Transport.site_distance]
    exact mul_pos (mesh r).property ((show 0 < δ * r by positivity).trans_le (hx i j hn))
  exact (dist_pos.mp hh) he

theorem Model.good (hp : Model K F φ) {x : Config 2 m} (hx : Domain x) :
    Good (F ∘ x) := by
  refine ⟨?_, fun i => (hp.2 _ (hx.2 i)).1, fun i => (hp.2 _ (hx.2 i)).2⟩
  obtain ⟨B, _, hb⟩ := hp.1.bounds
  intro i j h
  have hh := (hb _ (hx.2 i) _ (hx.2 j)).1
  rw [show F (x i) = F (x j) from h, dist_self, mul_zero] at hh
  exact hx.1 (dist_le_zero.mp hh)

def column (z : Spacing → Spacing) (f : Site → Site) (w : Site → ℝ)
    (l : Fin m → Fin 2) (x : Fin m → ↥(shell r)) : Observable :=
  fun σ => ((z (mesh r)).val^m * ∏ i, w (x i).val) *
      ∏ i, (σ (f (x i).val)).val (l i)

theorem column_continuous (z : Spacing → Spacing) (f : Site → Site) (w : Site → ℝ)
    (l : Fin m → Fin 2) (x : Fin m → ↥(shell r)) : Continuous (column z f w l x) :=
  continuous_const.mul (continuous_spinProduct (N := 2) l (fun i => f (x i).val))

theorem trimMap_eq (z : Spacing → Spacing) (P : Monomial r) (δ : ℝ)
    (f : Site → Site) (w : Site → ℝ) :
    P.trimMapEval δ f w = fun σ =>
      ∑ x with Spaced δ x, coefficient z P x * column z f w P.color x σ := by
  funext σ
  refine Finset.sum_congr rfl fun x _ => ?_
  have hh : 0 < (z (mesh r)).val := (z _).property
  rw [coefficient, column]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Mode
end
