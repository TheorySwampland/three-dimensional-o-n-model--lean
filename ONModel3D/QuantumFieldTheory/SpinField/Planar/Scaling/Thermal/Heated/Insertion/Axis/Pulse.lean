module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Axis.Turn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Pulse.Dyadic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation.Window

/-! A small magnetic pair after the exchange of two axes. The lattice reading
of the exchanged pair is the reading of the pair in the exchanged spin
configuration, up to its gain and its centering constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Axis

open Critical Critical.Interaction MeasureTheory NonGaussian Filter QFTInfra.Foundation
open Bond.Single (Pulse vector predicted)
open Exterior.Rotation (perm turn swapTest swapTest_apply)
open Infrared.Correlation (Active density)
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped InnerProductSpace

variable {ν : Bond.State} {S : LatticeFamily} {f : RealTest} (d : Fin 3)

/-- The exchange of the coordinates in space. -/
def flip : Point 2 ≃L[ℝ] Point 2 :=
  (LinearEquiv.funCongrLeft ℝ ℝ (perm d)).toContinuousLinearEquiv

theorem flip_apply (x : Point 2) : flip d x = x ∘ perm d := rfl

theorem flip_radius (x : Point 2) : Interaction.radius (flip d x) = Interaction.radius x :=
  congrArg Real.sqrt (Equiv.sum_comp (perm d) (fun i => x i ^ 2))

/-- A real test after the exchange. -/
def swap (g : RealTest) : RealTest := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (flip d) g

theorem swap_apply (g : RealTest) (x : Point 2) : swap d g x = g (x ∘ perm d) := rfl

theorem swap_swap (g : RealTest) : swap d (swap d g) = g := by
  ext x
  rw [swap_apply,swap_apply]
  congr 1
  funext i
  simp [perm]

theorem component_swap (i : Fin (2:ℕ+)) (g : RealTest) :
    componentTest i (swap d g) = swapTest d (componentTest i g) := by
  ext1 x
  rw [swapTest_apply]
  rfl

/-- A pair after the exchange. -/
def swapPair (H : Infrared.Dipole) : Infrared.Dipole := (swap d H.1,swap d H.2)

theorem swapPair_swapPair (H : Infrared.Dipole) : swapPair d (swapPair d H) = H :=
  Prod.ext (swap_swap d _) (swap_swap d _)

theorem field_turn (hS : IsRawField S) (z : ℝ) (a : Spacing) (σ : SpinConfiguration 2) :
    (z • S a σ).comp (swapTest d) = z • S a (σ ∘ turn d) := by
  apply ContinuousLinearMap.ext
  intro g
  let w : Spacing → Spacing := fun _ => ⟨1,one_pos⟩
  have ht := fun σ g => ((lattice_scaled hS w) a).2 σ g
  have hh := (turn d).hasSum_iff.mpr (ht σ (swapTest d g))
  have he := (hh.congr_fun (g := fun x => _) ?_).unique (ht (σ ∘ turn d) g)
  · have h₁ : (1:ℝ) • S a σ (swapTest d g) = (1:ℝ) • S a (σ ∘ turn d) g := he
    rw [one_smul,one_smul] at h₁
    change z • S a σ (swapTest d g) = z • S a (σ ∘ turn d) g
    rw [h₁]
  intro x
  have he : (fun i => a.val * (((turn d) x i : ℤ) : ℝ)) ∘ perm d =
      (fun i => a.val * (x i : ℝ)) := by
    funext i
    simp [turn,signedPermutation,Stress.direction,perm]
  simp only [Function.comp_apply,swapTest_apply,he]

theorem sample_turn (hS : IsRawField S) (z : Spacing → Spacing) (a : Spacing)
    (H : Infrared.Dipole) :
    turned d (Infrared.sample hS z a H) = Infrared.sample hS z a (swapPair d H) := by
  ext σ
  change H.read ((z a).val • S a (σ ∘ turn d)) = (swapPair d H).read ((z a).val • S a σ)
  rw [← field_turn d hS]
  simp only [Infrared.Dipole.read,magnetic,swapPair,component_swap]
  rfl

theorem leg_swap (Δ : ℝ) (s : Spacing) (g : RealTest) :
    Pulse.leg Δ s (swap d g) = swap d (Pulse.leg Δ s g) := by
  ext x
  rfl

theorem active_swap {H : Infrared.Dipole} (h : Active H) : Active (swapPair d H) := by
  have hc (g : RealTest) : (⇑(swap d g) : Point 2 → ℝ) = ⇑g ∘ (flip d).toHomeomorph := rfl
  refine ⟨⟨⟨?_,fun x => h.admissible.1.2 _⟩,⟨?_,fun x => h.admissible.2.2 _⟩⟩,?_,?_⟩
  · change HasCompactSupport ⇑(swap d H.1)
    rw [hc]
    exact h.admissible.1.1.comp_homeomorph _
  · change HasCompactSupport ⇑(swap d H.2)
    rw [hc]
    exact h.admissible.2.1.comp_homeomorph _
  · change Disjoint (tsupport ⇑(swap d H.1)) (tsupport ⇑(swap d H.2))
    rw [hc,hc,tsupport_comp_eq_preimage,tsupport_comp_eq_preimage]
    exact h.disjoint.preimage _
  obtain ⟨u,hu⟩ := h.positive
  refine ⟨fun i => u i ∘ perm d,?_⟩
  have hi (x : Point 2) : (x ∘ perm d) ∘ perm d = x := by
    funext i
    simp [perm]
  change 0 < H.1 ((u 0 ∘ perm d) ∘ perm d) * H.2 ((u 1 ∘ perm d) ∘ perm d)
  rw [hi,hi]
  exact hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Axis
