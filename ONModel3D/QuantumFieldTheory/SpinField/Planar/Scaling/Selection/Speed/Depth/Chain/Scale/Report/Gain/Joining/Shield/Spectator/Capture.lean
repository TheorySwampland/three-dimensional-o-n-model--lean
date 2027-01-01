module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Sense
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Tree.Fiber

/-! Extract a single density for a fixed drawing. The total integral is the ultralimit of the unaltered same lattice program. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator

open Speed.Depth.Radial.Magnetic.Word
open Speed.Depth.Radial.Magnetic.Word.Tree
open Critical Filter Network StatisticalMechanics Stress.Fixed NonGaussian MeasureTheory Finset
open Network.Diagram (Shape Data Branch Leg Chain first last center size Valid)
open Network.Diagram
open Network.Eliminate.Wall (Test Outer)
open scoped Topology
open Network.Eliminate (low)
open Meet.Weight (actual)

variable {s : Shape} {B : ℕ} {R : Spacing} {A : ℝ}
    {ν : Collision.State} {Q : FieldLaw 2} {Δ d : ℝ} {κ : Type} [Fintype κ]
    [FiniteDimensional ℝ (low Q Δ d)] {e : OrthonormalBasis κ ℝ (low Q Δ d)}
    {F : ∀ i, κ → Test i} {G : ℕ → κ → Outer}
    {S : LatticeFamily} {p : RealTest} {U : Set (FieldLaw 2)}
    {s₀ ℓ β b M C q : ℝ} {H : ℝ → ℝ} {w J : ℕ → ℝ}

open QFTInfra.Foundation (Point)
open Eliminate.Wall (channel)
open scoped Ring
open Recovery.Strong.Magnetic (info local_lattice)
open Zoom (views project bounded_project)
variable {O : Set (Point 2)} {z : Spacing → Spacing}
    {hν : IsFreeBoundaryState betaChi ν} {D K L T : ℝ} {x : Data s}
    {i : Option (Chain s)} {h : Fits R T A B x}
open Zoom (response Guard CylinderBound cylinder_view)
variable {W : Ultrafilter ℕ} {t : ℕ → ℝ} {μ : FieldLaw 2}

theorem capture (hS : IsRawField S)
    (ht : Tendsto (fun j => law ν S z (spacing (t j))) atTop (𝓝 μ))
    (hW : (W : Filter ℕ) ≤ atTop) (hK : 1 ≤ K) (g : Place R A B x i O)
    (hs : ∀ᶠ j in atTop, ∃ h : Fits R (t j) A B x, Series hν e F G h K L D q) :
    ∃ v : Field 2 → ℝ, Measurable v ∧ (∀ ω, |v ω| ≤ K^endpoints s * expense κ L^marks s) ∧
      CylinderBound μ O v (D^endpoints s * q^marks s) ∧
      Tendsto (fun j => Tree.read hν e F G R (t j) A B x) (W : Filter ℕ)
        (𝓝 (∫ ω, v ω ∂μ.toMeasure)) := by
  let P := fun j => ∃ h : Fits R (t j) A B x, Series hν e F G h K L D q
  let a := fun j => spacing (t j)
  have hh (j : ℕ) :
      ∃ Z : Observable, IsBoundedObservable Z ∧ (P j →
        (∀ σ, |Z σ| ≤ K^endpoints s * expense κ L^marks s) ∧
        (∫ σ, Z σ ∂ν.toMeasure) = Tree.read hν e F G R (t j) A B x ∧
        ∀ Y : Sight O, |∫ σ, Z σ * project S z (a j) Y.val σ ∂ν.toMeasure| ≤
          D^endpoints s * q^marks s) := by
    by_cases hp : P j
    · obtain ⟨h,he⟩ := hp
      rw [Tree.read_eq hν e F G h]
      obtain ⟨Z,hZ,hb⟩ := he.sense hS z hK g
      exact ⟨Z,hZ,fun _ => hb⟩
    exact ⟨fun _ => 0,⟨measurable_const,0,fun _ => abs_zero.le⟩,fun ha => (hp ha).elim⟩
  choose X hX hx using hh
  have hg : Guard ν S z a X O (K^endpoints s * expense κ L^marks s) := by
    intro Y hY
    filter_upwards [hs] with j hj
    have hb := bounded_project hS z (a j) hY
    rw [response,← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono (((hX j).mul hb).integrable ν).abs
      ((hb.integrable ν).abs.const_mul _) (fun σ => ?_))
    change |X j σ * project S z (a j) Y σ| ≤ _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ((hx j hj).1 σ) (abs_nonneg _)
  have hpos := mul_nonneg (pow_nonneg (zero_le_one.trans hK) (endpoints s))
    (pow_nonneg (zero_le_one.trans (expense_ge κ L)) (marks s))
  obtain ⟨v,hm,hv,he,hc⟩ := Guard.paired hS ht hW hX hg hpos
    (fun Y hY hb ε hε => hs.mono fun j hj =>
      ((hx j hj).2.2 ⟨Y,cylinder_view hY,hb⟩).trans (le_add_of_nonneg_right hε.le))
  refine ⟨v,hm,hv,hc,?_⟩
  have hl := he _ (clear O).property.1
  change Tendsto (fun j => ∫ σ, X j σ * 1 ∂ν.toMeasure) (W : Filter ℕ)
    (𝓝 (∫ ω, 1 * v ω ∂μ.toMeasure)) at hl
  simp only [mul_one,one_mul] at hl
  exact hl.congr' ((hs.filter_mono hW).mono fun j hj => (hx j hj).2.1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator
end
