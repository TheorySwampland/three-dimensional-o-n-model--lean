module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Transport
public import UniqueCFT.Geometry.Wedge.Translation
public import UniqueCFT.Entropy.WordTransport
import Mathlib.Tactic.Linarith

/-! Strong convergence of unitary sequences from eventual agreement on a cyclic algebra. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost

open Set Real Metric
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Geometry.Pulse (plane shadow develop above below)

variable {a c h r u t s w : ℝ} {x y z : ℂ}

open Loop.Time hiding plane
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Modular.Inclusion (Ground)
open Corner.Thin (Advance)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {X : H} {V U : Motion H} {A B : Set ℂ}
    {τ : ℕ → ℝ} {ℱ : Filter Light.Index}

local notation "𝓜" => planeNet G.net

open Filter
open scoped Topology

namespace Limit

variable {W Z : ℕ → Motion H} {M N : VonNeumannAlgebra H}


def Pointwise (W : ℕ → Motion H) (U : Motion H) : Prop :=
  ∀ x, Tendsto (fun n => W n x) atTop (𝓝 (U x))

omit [CompleteSpace H] in
theorem Pointwise.act (p : Pointwise W U) {f : ℕ → H} {x : H}
    (h : Tendsto f atTop (𝓝 x)) :
    Tendsto (fun n => W n (f n)) atTop (𝓝 (U x)) := by
  have he := (tendsto_iff_dist_tendsto_zero.mp h).add
    (tendsto_iff_dist_tendsto_zero.mp (p x))
  rw [zero_add] at he
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) he
  have hd := dist_triangle (W n (f n)) (W n x) (U x)
  rw [(W n).isometry.dist_eq] at hd
  exact hd

omit [CompleteSpace H] in
theorem Pointwise.mul (p : Pointwise W U) (q : Pointwise Z V) :
    Pointwise (fun n => W n * Z n) (U*V) := fun x => p.act (q x)

omit [CompleteSpace H] in
theorem Pointwise.inv (p : Pointwise W U) :
    Pointwise (fun n => (W n)⁻¹) U⁻¹ := by
  intro x
  rw [tendsto_iff_dist_tendsto_zero]
  have h := (p (U.symm x)).dist (tendsto_const_nhds (x := x))
  simp only [LinearIsometryEquiv.apply_symm_apply,dist_self] at h
  exact h.congr fun n => by
    change dist (W n (U.symm x)) x = dist ((W n).symm x) (U.symm x)
    rw [← (W n).isometry.dist_eq ((W n).symm x),LinearIsometryEquiv.apply_symm_apply,dist_comm]

theorem Pointwise.conj (p : Pointwise W U) (A : H →L[ℂ] H) (x : H) :
    Tendsto (fun n => (W n).conjStarAlgEquiv A x) atTop (𝓝 (U.conjStarAlgEquiv A x)) :=
  p.act ((A.continuous.tendsto _).comp (p.inv x))

theorem Pointwise.closed (p : Pointwise W U) (h : ∀ᶠ n in atTop, conjugate (W n) M ≤ N) :
    conjugate U M ≤ N := by
  intro Y hY
  obtain ⟨A,rfl⟩ := U.conjStarAlgEquiv.surjective Y
  have hm : A ∈ M := by
    change U.conjStarAlgEquiv A ∈ conjugate U M at hY
    rwa [mem_conjugate,StarAlgEquiv.symm_apply_apply] at hY
  refine mem_of_strong ?_ (p.conj A)
  filter_upwards [h] with n hn
  exact hn (mem_conjugate.mpr (by rw [StarAlgEquiv.symm_apply_apply]; exact hm))

theorem Pointwise.carries (p : Pointwise W U) {f : Point → Point}
    (h : ∀ᶠ n in atTop, Carries G (W n) f) : Carries G U f :=
  fun ha hb hs => p.closed (h.mono fun _ hn => hn ha hb hs)

end Limit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost
end
