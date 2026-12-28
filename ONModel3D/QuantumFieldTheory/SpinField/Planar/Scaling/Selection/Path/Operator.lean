module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Flow
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.MeanValue

/-! A single field acts on the two tables. It may lose weight in the
table component, while the feedback to the drift has a fixed weight. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path

open Set

structure Operator (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ → Type*) [∀ r, NormedAddCommGroup (T r)] [∀ r, NormedSpace ℝ (T r)] where
  domain : ∀ r, Set (T r)
  convex : ∀ r ∈ Ioc (0 : ℝ) 1, Convex ℝ (domain r)
  response : ∀ r s, T s → E →L[ℝ] T r
  feedback : T 1 → E →L[ℝ] E

namespace Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ → Type*} [∀ r, NormedAddCommGroup (T r)] [∀ r, NormedSpace ℝ (T r)]
    {A : Operator E T} {P : Flow E T} {C : ℝ}

/-- First derivative bounds on the common domains. -/
structure Bounds (A : Operator E T) (C : ℝ) : Prop where
  table : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ s ∈ Ioo 0 r, ∀ z ∈ A.domain s,
    DifferentiableAt ℝ (A.response r s) z ∧ ‖fderiv ℝ (A.response r s) z‖ ≤ C / (r - s)
  drift : ∀ z ∈ A.domain 1,
    DifferentiableAt ℝ A.feedback z ∧ ‖fderiv ℝ A.feedback z‖ ≤ C

/-- Compatibility of the actual and reference trajectories with the operator. -/
structure Along (A : Operator E T) (P : Flow E T) : Prop where
  mem : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    (P.table s).actual (P.v t) ∈ A.domain s ∧ (P.table s).reference t ∈ A.domain s
  table : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ s ∈ Ioo 0 r, ∀ t ∈ Icc (0 : ℝ) 1,
    (P.table r).field t = A.response r s ((P.table s).actual (P.v t)) ∧
    (P.table r).fixed t = A.response r s ((P.table s).reference t)
  drift : ∀ t ∈ Icc (0 : ℝ) 1,
    P.drift.field t = A.feedback ((P.table 1).actual (P.v t)) ∧
    P.drift.fixed t = A.feedback ((P.table 1).reference t)

theorem Bounds.loss (h : A.Bounds C) (hp : A.Along P)
    {r s t : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) (hs : s ∈ Ioo 0 r) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖(P.table r).field t - (P.table r).fixed t‖ ≤ C / (r - s) * (P.table s).gap P.v t := by
  have hs' : s ∈ Ioc (0 : ℝ) 1 := ⟨hs.1, hs.2.le.trans hr.2⟩
  obtain ⟨hy, hz⟩ := hp.mem s hs' t ht
  obtain ⟨ha, hb⟩ := hp.table r hr s hs t ht
  rw [ha, hb]
  exact (A.convex s hs').norm_image_sub_le_of_norm_fderiv_le
    (fun z hZ => (h.table r hr s hs z hZ).1) (fun z hZ => (h.table r hr s hs z hZ).2) hz hy

theorem Bounds.last (h : A.Bounds C) (hp : A.Along P)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖P.drift.field t - P.drift.fixed t‖ ≤ C * (P.table 1).gap P.v t := by
  have h1 : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  obtain ⟨hy, hz⟩ := hp.mem 1 h1 t ht
  obtain ⟨ha, hb⟩ := hp.drift t ht
  rw [ha, hb]
  exact (A.convex 1 h1).norm_image_sub_le_of_norm_fderiv_le
    (fun z hZ => (h.drift z hZ).1) (fun z hZ => (h.drift z hZ).2) hz hy

/-- Only the linear coefficient of the analytic expansion at each
table is needed for the loss bound. -/
theorem Bounds.of_series
    (hw : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ s ∈ Ioo 0 r, ∀ z ∈ A.domain s,
      ∃ p : FormalMultilinearSeries ℝ (T s) (E →L[ℝ] T r),
      HasFPowerSeriesAt (A.response r s) p z ∧ ‖p 1‖ ≤ C / (r - s))
    (hd : ∀ z ∈ A.domain 1, ∃ p : FormalMultilinearSeries ℝ (T 1) (E →L[ℝ] E),
      HasFPowerSeriesAt A.feedback p z ∧ ‖p 1‖ ≤ C) :
    A.Bounds C := by
  constructor
  · intro r hr s hs z hz
    obtain ⟨p, hp, hb⟩ := hw r hr s hs z hz
    refine ⟨hp.differentiableAt, ?_⟩
    rwa [hp.hasFDerivAt.fderiv, LinearIsometryEquiv.norm_map]
  intro z hz
  obtain ⟨p, hp, hb⟩ := hd z hz
  refine ⟨hp.differentiableAt, ?_⟩
  rwa [hp.hasFDerivAt.fderiv, LinearIsometryEquiv.norm_map]

end Operator
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path
