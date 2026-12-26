module

public import ONModel3D.StatisticalMechanics.Susceptibility.Probe.Curve
import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Identity

/-! The covariance comparison in the plane implies the differential inequality
of semicircle.md (2), paired with a vector of prescribed length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Probe.Plane

open LeeYang
open LayerBridge.Capacity (covariance_add covariance_scale)
open ExternalField.Decay (continuous_coord admits_graphAction)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {D : ℝ} (A : Frame N V E D)

def direction (p q h : V → ℝ) := beam h A.k + beam p A.i + beam q A.j

omit [Fintype V] in
theorem direction_causal {p q h : V → ℝ} (hh : ∀ y, 0 ≤ h y)
    (hb : ∀ y, p y ^ 2 + q y ^ 2 ≤ h y ^ 2) :
    direction A p q h ∈ causal V A.k := by
  refine ⟨by simp [direction], fun y => ?_⟩
  have hk : direction A p q h (some (y, A.k)) = h y := by
    simp [direction, beam_some, A.ik.symm, A.jk.symm]
  rw [hk]
  refine ⟨hh y, ?_⟩
  rw [Finset.sum_eq_add_of_mem A.i A.j (Finset.mem_erase.mpr ⟨A.ik, Finset.mem_univ _⟩)
    (Finset.mem_erase.mpr ⟨A.jk, Finset.mem_univ _⟩) A.ij]
  · simpa [direction, beam_some, A.ij, A.ij.symm, A.ik, A.jk] using hb y
  · intro l hl hne
    simp [direction, beam_some, (Finset.mem_erase.mp hl).1, hne.1, hne.2]

theorem signal_direction (p q h : V → ℝ) (σ : V → Spin N) :
    signal A.k (direction A p q h) σ =
      (source A p q σ : ℂ) - Complex.I * (projection h A.k σ : ℂ) := by
  simp only [direction, signal_add, signal_projection, phase, ite_true, ite_eq_right A.ik,
    ite_eq_right A.jk, source]
  push_cast
  ring

theorem project_site (x : V) (a : Fin N) (c : ℝ) (σ : V → Spin N) :
    projection (Pi.single x c) a σ = c * (σ x).val a := by
  simp [projection, Pi.single_apply]

theorem compare {f g p q : V → ℝ} (hg : ∀ y, 0 ≤ g y)
    (hb : ∀ y, p y ^ 2 + q y ^ 2 ≤ g y ^ 2) (x : V)
    {a b c : ℝ} (hc : 0 ≤ c) (hab : a^2 + b^2 ≤ c^2) :
    a * covariance (energy A f g) (fun σ => (σ x).val A.i) (source A p q) +
    b * covariance (energy A f g) (fun σ => (σ x).val A.j) (source A p q) ≤
      c * read A f g x A.j := by
  have h : Admits A.k (energy A f g) :=
    admits_graphAction A.u A.v A.ferro (field_k A f g) (fun _ _ => le_rfl) (fun _ => rfl)
  have hu : direction A (Pi.single x a) (Pi.single x b) (Pi.single x c) ∈ causal V A.k := by
    refine direction_causal A (fun y => by rw [Pi.single_apply]; split <;> simp [hc]) ?_
    intro y
    by_cases hy : y = x <;> simp [hy, hab]
  have hs := h.compare hu (direction_causal A hg hb)
    (continuous_source A _ _) (continuous_projection _ A.k)
    (continuous_source A _ _) (continuous_projection _ A.k)
    (signal_direction A _ _ _) (signal_direction A _ _ _)
  have he : source A (Pi.single x a) (Pi.single x b) =
      fun σ => a * (σ x).val A.i + b * (σ x).val A.j := by
    funext σ; rw [source, project_site, project_site]
  have hd : projection (Pi.single x c) A.k = fun σ => c * (σ x).val A.k :=
    funext fun σ => project_site _ _ _ _
  rw [he, hd, covariance_comm, covariance_add (continuous_energy A f g) (continuous_source A p q)
    (F := source A p q) (G := fun σ => a * (σ x).val A.i) (D := fun σ => b * (σ x).val A.j)
    ((continuous_coord x A.i).const_mul _) ((continuous_coord x A.j).const_mul _),
    covariance_scale, covariance_scale, covariance_comm _ _ (projection g A.k), covariance_scale,
    covariance_comm _ (projection g A.k), projected, covariance_comm _ (source A p q),
    covariance_comm _ (source A p q)] at hs
  exact hs

theorem velocity {f g p q : V → ℝ} {t : ℝ} (hg : ∀ y, 0 ≤ g y)
    (hb : ∀ y, (t * p y)^2 + (t * q y)^2 ≤ g y^2) (x : V) (X Y : ℝ) :
    t * (2*X*Y * covariance (energy A f g) (fun σ => (σ x).val A.i) (source A p q) +
      (Y^2-X^2) * covariance (energy A f g) (fun σ => (σ x).val A.j) (source A p q)) ≤
      (X^2+Y^2) * read A f g x A.j := by
  have h := compare A (f := f) (p := t • p) (q := t • q) hg hb x
    (a := 2*X*Y) (b := Y^2-X^2) (c := X^2+Y^2) (by positivity) (le_of_eq (by ring))
  rw [source_scale, covariance_scale, covariance_scale] at h
  exact le_trans (le_of_eq (by ring)) h

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Probe.Plane
end
