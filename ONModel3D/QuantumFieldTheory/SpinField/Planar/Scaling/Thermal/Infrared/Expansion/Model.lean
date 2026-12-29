module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Expansion.Approximation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Expansion.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Expansion.Sector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Expansion.Report
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge.Detection

/-! A test family at every dyadic radius gives a physical
observation. Positive cosine words in the closure provide the
separation used to recover the finite spectral projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Expansion

open Critical Filter MeasureTheory Stress
open QFTInfra.Foundation QFTInfra.CFT
open Uniqueness.Rank.Radial.Projection (Separates project project_pair)
open scoped Topology InnerProductSpace

open Stress.Insertion.Radial hiding Band
open Dose.Leg
open Reheat (componentKernel)
open Correlation (tick tick_unit outer)
open Wedge (window)
variable {Q : FieldLaw 2} {Δ e J p : ℝ}
    {F : Type} [AddCommGroup F] [Module ℝ F]
    {f : F →ₗ[ℝ] Magnetic (componentKernel Q) Δ} {R : ℕ → ℕ → F →ₗ[ℝ] ℝ}
    {h : Dose.Leg.Geometry (componentKernel Q) Δ}
    {L : ℕ → Row} {G : ℝ → ℝ} {H : Dipole} {r S z : ℕ → ℝ}
    {K M C : ℝ} {n : ℕ}

theorem Leg.separates (hl : Leg h e f R) :
    Separates (Insert.neutral (componentKernel Q) Δ) f := by
  intro y hy hh
  refine Dose.Neutral.Fourier.separate ?_ ?_ hy
  · obtain ⟨A,hA,_⟩ := hl.unit
    rw [← hA,real_inner_comm,hh]
  intro n b
  by_contra hz
  let w := b.read (componentKernel Q) Δ
  let ε := |⟪y,w⟫_ℝ| / (‖y‖+1)
  have he : 0 < ε := div_pos (abs_pos.mpr hz) (by positivity)
  obtain ⟨A,hA,_⟩ := hl.word n b 0 ε he
  have hb := (abs_real_inner_le_norm (f A-w) y).trans_lt
    ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_right hA (by positivity : 0 < ‖y‖+1)))
  rw [inner_sub_left,hh,zero_sub,abs_neg,real_inner_comm y w,
    show ε * (‖y‖+1) = |⟪y,w⟫_ℝ| from div_mul_cancel₀ _ (by positivity)] at hb
  exact lt_irrefl _ hb

structure Model (h : Dose.Leg.Geometry (componentKernel Q) Δ)
    (L : ℕ → Row) (G : ℝ → ℝ) (H : Dipole) (r S z : ℕ → ℝ)
    (f : F →ₗ[ℝ] Magnetic (componentKernel Q) Δ) (R : ℕ → ℕ → F →ₗ[ℝ] ℝ) : Prop where
  neutral : ∀ A, f A ∈ Insert.neutral (componentKernel Q) Δ
  nested : Nested f R
  recover : Recovery L G H r S z f R
  report : ∃ Y, Reports L G H r S z Y R
  leg : Leg h (Channel.bottom (componentKernel Q) Δ) f R
  here : Approximates f R (measured L G H Correlation.outer r S z 1) (window (componentKernel Q) Δ)
  twice : Approximates f R (measured L G H Correlation.outer r S z 2)
    (fun x => window (componentKernel Q) Δ (flow (magneticExtension (componentKernel Q)) Δ (1/2) x))

theorem Model.observation (m : Model h L G H r S z f R)
    (ht : Trial L G H r S z Δ p C M K n)
    (hp : 0 < p) (hg : p < 4*Δ)
    (hb : ∀ J, FiniteDimensional ℝ
      (Stress.Insertion.Radial.Band (magneticExtension (componentKernel Q)) Δ J)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Wedge.Observation (L ∘ φ) G H Q Δ p (r ∘ φ) (S ∘ φ) (z ∘ φ) := by
  obtain ⟨φ,u,J,hφ,hr,hu,hm⟩ :=
    sector h.conformal h.bounded (Submodule.isClosed_topologicalClosure _)
      (Wedge.Ground.flow_mem h) m.neutral m.leg.separates m.nested ht m.recover hp hg hb
  obtain ⟨Y,hY⟩ := m.report
  exact ⟨φ,hφ,h,u 0,J,tick,u,m.leg.source hφ hr hu hm,m.here.limit hφ hr,
    m.twice.limit hφ hr,hY.record h.conformal h.bounded hu hφ hr⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Expansion
end
