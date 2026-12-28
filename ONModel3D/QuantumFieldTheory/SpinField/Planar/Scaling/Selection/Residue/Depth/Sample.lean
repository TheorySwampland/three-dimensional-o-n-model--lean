module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Depth.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Fixed.Convergence

/-! At fixed complexity and fixed depth only finitely many site
patterns are read. The real reduction of their probabilities can be
followed by any analytic operation at the limiting constant terms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Depth

open Filter Selection.Path Restriction
open scoped Topology

variable {ι : Type} [Fintype ι] {σ V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {l : Filter σ} {a : Terminal.Arc ι} {F : ι → MvPowerSeries ι ℂ} {m n : ℕ}

def input (a : Terminal.Arc ι) (q : Fin n → MvPowerSeries ι ℂ) :
    FormalMultilinearSeries ℝ ℝ (Fin n → ℝ) :=
  fun i => ContinuousMultilinearMap.mkPiRing ℝ (Fin i)
    (fun j => (PowerSeries.coeff i (a (q j))).re)

omit [Fintype ι] in
theorem input_coeff (a : Terminal.Arc ι) (q : Fin n → MvPowerSeries ι ℂ) (i : ℕ) :
    (input a q).coeff i = fun j => (PowerSeries.coeff i (a (q j))).re := by
  simp [input, FormalMultilinearSeries.coeff]

theorem origin_input (ha : IsLocalHom a) (q : Fin n → MvPowerSeries ι ℂ) :
    origin (input a q) = fun i => (MvPowerSeries.constantCoeff (q i)).re := by
  rw [show origin (input a q) = (input a q).coeff 0 from
    congrArg (input a q 0) (Subsingleton.elim _ _), input_coeff]
  simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, Fixed.constant ha]

structure Sample (ι : Type) (σ V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  count : ℕ
  laws : Fin count → MvPowerSeries ι ℂ
  actual : σ → Fin count → MvPowerSeries ι ℂ
  kernel : FormalMultilinearSeries ℝ (Fin count → ℝ) V
  radius : 0 < kernel.radius

namespace Sample

def center (M : Sample ι σ V) : Fin M.count → ℝ :=
  fun j => (MvPowerSeries.constantCoeff (M.laws j)).re

def read (M : Sample ι σ V) (a : Terminal.Arc ι) (q : Fin M.count → MvPowerSeries ι ℂ) :
    ℕ → V :=
  (substitute M.kernel M.center (input a q)).coeff

/-- Fixed-position convergence at layer -j. The coordinate change in
the limiting law is retained at every order. -/
def Observed (M : Sample ι σ V) (l : Filter σ) (F : ι → MvPowerSeries ι ℂ) (j : ℕ) : Prop :=
  ∀ i d, Tendsto (fun s => MvPowerSeries.coeff d (M.actual s i)) l
    (𝓝 (MvPowerSeries.coeff d (rewind F j (M.laws i))))

variable {M : Sample ι σ V} {j : ℕ}

theorem Observed.input_limit (h : M.Observed l F j) (hF : Flat F) (ha : IsLocalHom a)
    (hz : ∀ i, ∀ k ≤ m, PowerSeries.coeff k (a (F i)) = 0) (k : ℕ) (hk : k ≤ m) :
    Tendsto (fun s => (input a (M.actual s)).coeff k) l (𝓝 ((input a M.laws).coeff k)) := by
  simp only [input_coeff]
  apply tendsto_pi_nhds.mpr
  intro i
  have ht := Fixed.arc_limit ha (h i) k
  rw [hF.stationary ha hz _ j k hk] at ht
  exact (Complex.continuous_re.tendsto _).comp ht

private theorem at_zero (v : FormalMultilinearSeries ℝ ℝ (Fin n → ℝ)) :
    v.coeff 0 = origin v := congrArg (v 0) (Subsingleton.elim _ _)

theorem Observed.limit [CompleteSpace V] (h : M.Observed l F j) (hF : Flat F) (ha : IsLocalHom a)
    (hz : ∀ i, ∀ k ≤ m, PowerSeries.coeff k (a (F i)) = 0) :
    Tendsto (fun s => M.read a (M.actual s) m) l (𝓝 (M.read a M.laws m)) := by
  have hv := h.input_limit hF ha hz
  have ht := hv 0 (Nat.zero_le m)
  simp only [at_zero] at ht
  have he : origin (input a M.laws) = M.center := origin_input ha _
  rw [he] at ht
  unfold read substitute
  apply continuous_comp
  · intro i _
    rw [he, sub_self]
    exact (M.kernel.analyticAt_changeOrigin M.radius i).continuousAt.tendsto.comp
      (tendsto_sub_nhds_zero_iff.mpr ht)
  intro i hi
  rcases i with _ | i
  · simp only [FormalMultilinearSeries.coeff, centered_zero, _root_.zero_apply]
    exact tendsto_const_nhds
  simp only [centered, FormalMultilinearSeries.coeff, Nat.succ_ne_zero, ite_false]
  exact hv _ hi

end Sample
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Depth
end
