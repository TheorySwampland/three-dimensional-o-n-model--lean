module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Inverse.Equation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Inverse.Label

/-! The two charged histories are supported on the upper indices. Read each of their sums through the same split into templates and point colors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Inverse

open Filter Network Resolve
open Network.Flow (Frame Wide Tuning)
open Boundary (level slice ladder anchor embed center inject top bottom)
open Exterior (roll charged sync unweight)
open scoped Classical Topology _root_.Ring

set_option maxHeartbeats 3200000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1536

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : Frame κ} {N : Tuning κ} {r : ℕ} {o : F.Tables} {V : Flow.Family → ℝ}
    {γ : ℝ} (s : F.Solvable ι N r o V) (u : Wide)

local notation "X₀" => (κ ⊕ Fin 2) → ℝ
local notation "G₀" => Fin r → ℝ
local notation "D₀" => (Fin r → ℝ) →L[ℝ] (κ ⊕ Fin 2) → ℝ
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
local notation "U₀" => Both (X →L[ℝ] (κ ⊕ Fin 2) → ℝ)

open Exterior (charged_at)
variable (hγ : γ ∈ Set.Ioc (0:ℝ) 1) (hk : 1/2 < γ^F.long)
    (T : F.Tables) (Y : Both (X →L[ℝ] (κ ⊕ Fin 2) → ℝ)) (n : ℤ) (x : X)

section

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem upper_sum {f : ℕ → (κ → ℝ)} {z : X₀} (h : HasSum (fun j => Boundary.inject (f j)) z) :
    HasSum f (pair z).1 ∧ (pair z).2 = 0 := by
  refine ⟨Boundary.top.hasSum h,?_⟩
  exact (Boundary.bottom.hasSum h).unique (show HasSum (fun _ : ℕ => (0 : Fin 2 → ℝ)) 0 from hasSum_zero)

end

include hγ hk

theorem template_sum :
    HasSum (fun j => (F.release j • Flow.matrix
      (Boundary.level _ j (Boundary.slice _ u ((Boundary.ladder s s.climb rfl).map T))))
        (pair (unweight γ (n+Shell.jump F.long false 1 j) Y x)).1)
      (pair (unweight γ n (template s u X γ T Y) x)).1 ∧
    (pair (unweight γ n (template s u X γ T Y) x)).2 = 0 := by
  apply upper_sum (κ := κ)
  refine (charged_at (E := (κ ⊕ Fin 2) → ℝ) (P := κ × κ) hγ hk false 1 (Boundary.embed.comp Flow.matrix) (Boundary.release_le F)
    (Boundary.slice _ u ((Boundary.ladder s s.climb rfl).map T)) Y n x).congr_fun fun j => ?_
  rw [_root_.smul_apply,_root_.smul_apply,map_smul]
  rfl

theorem colors_sum :
    HasSum (fun j => ((1/2:ℝ)^j • Flow.matrix
      (Boundary.level _ j (Boundary.slice _ u ((Boundary.anchor s).map T))))
        (pair (unweight γ (n+Shell.jump F.long false 0 j) Y x)).2)
      (pair (unweight γ n (colors s u X γ T Y) x)).1 ∧
    (pair (unweight γ n (colors s u X γ T Y) x)).2 = 0 := by
  apply upper_sum (κ := κ)
  refine (charged_at (E := (κ ⊕ Fin 2) → ℝ) (P := κ × Fin 2) hγ hk false 0 Boundary.center half_le
    (Boundary.slice _ u ((Boundary.anchor s).map T)) Y n x).congr_fun fun j => ?_
  rw [_root_.smul_apply,_root_.smul_apply,map_smul]
  rfl

theorem equation_at :
    pair (unweight γ n (equation s u X γ T Y) x) =
      pair (Flow.borderBase N.normal (unweight γ n Y x)) -
        ((pair (unweight γ n (template s u X γ T Y) x)).1,0) +
        ((pair (unweight γ n (colors s u X γ T Y) x)).1,0) := by
  have he (a b c : U₀) :
      unweight γ n (a-b+c) x =
        unweight γ n a x - unweight γ n b x + unweight γ n c x := by
    rw [unweight,map_add,map_sub,_root_.add_apply,_root_.sub_apply,smul_add,smul_sub]
    rfl
  rw [equation,_root_.add_apply,_root_.sub_apply,he,map_add,map_sub,
    Exterior.roll_at hγ,add_zero]
  have ht : pair (unweight γ n (template s u X γ T Y) x) =
      ((pair (unweight γ n (template s u X γ T Y) x)).1,0) :=
    Prod.ext rfl (template_sum s u hγ hk T Y n x).2
  have hc : pair (unweight γ n (colors s u X γ T Y) x) =
      ((pair (unweight γ n (colors s u X γ T Y) x)).1,0) :=
    Prod.ext rfl (colors_sum s u hγ hk T Y n x).2
  exact congrArg₂ (· + ·) (congrArg (_ - ·) ht) hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Inverse
end
