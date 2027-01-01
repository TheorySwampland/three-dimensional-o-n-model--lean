module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Increment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Pressure.Marked
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Price.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Pay a collection of disjoint masked readings once on each side of a field comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut kernel)
open Selection.Speed (spacing)
open QFTInfra.Foundation (Point radius)
open QFTInfra.LatticeMaximalCorrelation (shift shift_smul)
open Source.Lattice (Window)
open Source.Insertion (cov drive bulk)
open scoped Topology

variable {F G : Frame} {X Y : Observable} {u v t s a b c d L R : ℝ} {w : Window}
    {x y : Point 2} {z : Site} {f g ω ψ : Point 2 → ℝ}

open WallFilter (m Polar Reading)
open Equator.Quiet.Profile.Insertion (Rate Pricing PositiveSource)
variable {M K H J α ε q l b₁ n : ℝ}

open Price (Paid Packing bundle Hole)
open Single
open Stress.Fixed.Gap
open Stress.Fixed.Construction.WallGate
open Equator.Quiet.Profile.Insertion (CompactSource)
variable {ν : Construction.Mesh.Grid.Law} {i : ℕ} {Z W D U : Finset Site}
    {p₀ p₁ h₀ : Site → ℝ} {C B r : ℝ}

variable {ι : Type} {b₀ : ι → Hole} {I : Finset ι} {η : ℝ}

theorem bundle_bounded (b₀ : ι → Hole) (I : Finset ι) :
    IsBoundedObservable (bundle b₀ I 1) := by
  have hp := Price.product_bounded I (fun i => (b₀ i).value) (fun i => (b₀ i).value_bounded)
  unfold Price.bundle
  simpa only [Pi.one_apply,mul_one] using hp

def charge (K : ℝ) (b₀ : ι → Hole) (I : Finset ι) := ∏ i ∈ I, K*(b₀ i).charge

theorem packing (h : Packing D U b₀ I) (hs : D ⊆ W) : U ⊆ Price.remaining W b₀ I :=
  (show Packing W U b₀ I from
    ⟨h.inside.trans hs,fun j hj => (h.room j hj).trans hs,h.clear,h.apart⟩).subset

theorem packed (hν : IsFreeBoundaryState betaChi F.ν)
    (hρ : 0 < F.ρ) (hf : PositiveSource f H) (ha : Price.Rate K)
    (h : Packing D U b₀ I) (hu : F.CoversField f U) :
    |Source.Expansion.raw F f (bundle b₀ I 1)| ≤ charge K b₀ I * F.mass f := by
  have hh := h.paid ha (Frame.site_nonneg hρ hf.nonneg)
    (fun z _ hz => hu.site_support hρ z hz)
    (show IsBoundedObservable (1:Observable) from .of_continuous continuous_const)
    (fun _ _ _ => rfl) (M := 1) (by
      intro W _
      simp only [Pi.one_apply,abs_one,Price.mean_eq,one_mul,Price.mass]
      exact div_self_le_one _)
  rw [mul_one] at hh
  exact Pressure.raw_bound hν hρ hf hh

def jump (F G : Frame) (f g : Point 2 → ℝ) : Observable :=
  fun ξ => exp (G.field g ξ - F.field f ξ) - 1

theorem jump_eq (hu : F.CoversField f U) (hv : G.CoversField g U)
    (hρ : 0 < F.ρ) (hρ' : 0 < G.ρ) (hf : Integrable f) (hg : Integrable g) :
    jump F G f g = fun ξ => exp (Price.probe U (G.site g-F.site f) ξ)-1 := by
  unfold jump
  rw [hu.probe hρ hf,hv.probe hρ' hg,probe_sub]
  rfl

theorem jump_bound (hu : F.CoversField f U) (hv : G.CoversField g U)
    (hρ : 0 < F.ρ) (hρ' : 0 < G.ρ) (hf : Integrable f) (hg : Integrable g) :
    IsBoundedObservable (jump F G f g) ∧ DependsOn (jump F G f g) (U : Set Site) := by
  rw [jump_eq hu hv hρ hρ' hf hg]
  refine ⟨(Price.exp_bounded (Price.probe_bounded _ _)).sub
    (show IsBoundedObservable (1:Observable) from .of_continuous continuous_const),?_⟩
  intro ξ ζ h
  have he : Price.probe U (G.site g-F.site f) ξ = Price.probe U (G.site g-F.site f) ζ :=
    Finset.sum_congr rfl (fun i hi => by rw [h i hi])
  exact congrArg (fun t => exp t - 1) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
