module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Inverse.Equation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Inverse.Static
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Inverse.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Boundary.Source

/-! At every sheet near the reference the delayed row sends the corrected analytic point solution to the original source trajectory, uniformly in signed time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Inverse

open Filter Network Resolve
open Network.Flow (Frame Wide Tuning)
open Boundary (level slice ladder anchor embed center inject top bottom)
open scoped Classical Topology _root_.Ring

set_option maxHeartbeats 1600000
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

open Boundary (phase point value color near rhs)
open Fold.Time (Margin)
open Chart.Phase (geometric)

theorem act [Nonempty κ] (α : Wide) (T : F.Tables)
    (M : (G₀) →L[ℝ] G₀) (Y L W : D₀) (R : X →L[ℝ] G₀)
    (hi : γ ∈ Set.Ioc (0:ℝ) 1) (hk : 1/2 < γ^F.long)
    (hv : IsUnit (1+M) ∧ IsUnit (Resolve.upper X γ (1+M)) ∧ IsUnit (Resolve.lower X γ (1+M)))
    (hs : ∀ y, HasSum (fun j => pTerm s α T j y - zTerm s α T j y)
      (Flow.borderBase N.normal y - Boundary.point s α T y))
    (hd : ∀ x, HasSum (fun j =>
      pTerm s α T j (Y (geometric (1+M) (Shell.jump F.long false 1 j) x)) -
      zTerm s α T j (Y (geometric (1+M) (Shell.jump F.long false 0 j) x))) (L x))
    (hx : ∀ x, Boundary.point s α T (Y x) - L (M x) = W x) :
    equation s α X γ T (trajectory γ (1+M) Y R) = trajectory γ (1+M) W R := by
  let A := trajectory γ (1+M) Y R
  rw [equation,_root_.add_apply,_root_.sub_apply]
  exact trajectory_action (M := M) (P := pTerm s α T) (Z := zTerm s α T)
    (p := Shell.jump F.long false 1) (z := Shell.jump F.long false 0)
    (Y := Y) (L := L) (rhs := W) (B := Flow.borderBase N.normal)
    (K := Boundary.point s α T) (U := template s α X γ T A) (V := colors s α X γ T A)
    hi hv.1 hv.2.1 hv.2.2 R hs hd hx
    (charged_matched (E := X₀) (P := κ × κ) hi hk false 1 (Boundary.embed.comp Flow.matrix) (Boundary.release_le F)
      (Boundary.slice _ α ((Boundary.ladder s s.climb rfl).map T)) A)
    (charged_matched (E := X₀) (P := κ × Fin 2) hi hk false 0 Boundary.center half_le (Boundary.slice _ α ((Boundary.anchor s).map T)) A)
    (Exterior.charged_at (E := X₀) (P := κ × κ) hi hk false 1 (Boundary.embed.comp Flow.matrix) (Boundary.release_le F)
      (Boundary.slice _ α ((Boundary.ladder s s.climb rfl).map T)) A)
    (Exterior.charged_at (E := X₀) (P := κ × Fin 2) hi hk false 0 Boundary.center half_le (Boundary.slice _ α ((Boundary.anchor s).map T)) A)

variable [Nonempty κ] {s u} {α : Wide} {δ θ : ℝ}
    (h : Margin F δ) (data : s.PeriodData) (hα : α.val ≤ u.val)
    (hθ : θ ∈ Set.Ioo (0:ℝ) 1)

def measured (c : Fin 2) (T : F.Tables) : D₀ :=
  Boundary.value (Boundary.color (Boundary.near h data hα hθ) c) α θ (Boundary.phase s α u T) T

theorem measured_analytic (c : Fin 2) :
    AnalyticAt ℝ (measured h data hα hθ c) o :=
  Boundary.value_analytic (Boundary.color (Boundary.near h data hα hθ) c) α hθ
    (Boundary.phase_analytic s hα) (Boundary.phase_zero data hα)

include data hα hθ in
theorem rhs_analytic (c : Fin 2) :
    AnalyticAt ℝ (Boundary.rhs s h α u θ c) o :=
  Chart.analytic_comp analyticAt_const
    (Boundary.value_analytic (Boundary.color (Boundary.entrance s h) c) α hθ
      (Boundary.phase_analytic s hα) (Boundary.phase_zero data hα))

theorem solution (hp : F.Paid N F.bound) (ht : Time.discount F δ < θ)
    (hγ : γ ∈ Set.Ioo (0:ℝ) 1) (hk : 1/2 < γ^F.long) :
    ∀ᶠ T in 𝓝 o, ∀ c, ∀ R : X →L[ℝ] G₀,
      equation s α X γ T (trajectory γ (1+Boundary.phase s α u T) (measured h data hα hθ c T) R) =
        trajectory γ (1+Boundary.phase s α u T) (Boundary.rhs s h α u θ c T) R := by
  have hi : γ ∈ Set.Ioc (0:ℝ) 1 := ⟨hγ.1,hγ.2.le⟩
  have h₀ := (Boundary.phase_analytic s hα).continuousAt.tendsto
  rw [Boundary.phase_zero data hα] at h₀
  have h₁ := h₀.const_add (1 : (G₀) →L[ℝ] G₀)
  rw [add_zero] at h₁
  filter_upwards [static s α hp,Boundary.point_solution h data hα hθ ht,
    h₁.eventually (Resolve.valid (X := X) hγ),
    h₀.eventually (recover_near _ h.unit)] with T hs he hv hr c R
  let M := Boundary.phase s α u T
  let Y := measured h data hα hθ c T
  let L := Boundary.delay s α (Time.discount F δ) T M Y
  let p := Shell.jump F.long false 1
  let z := Shell.jump F.long false 0
  have hd (x : G₀) :
      HasSum (fun j => pTerm s α T j (Y (geometric (1+M) (p j) x)) -
        zTerm s α T j (Y (geometric (1+M) (z j) x))) (L x) :=
    (ContinuousLinearMap.apply ℝ (X₀) x).hasSum (Boundary.delay_sum h s α T M Y hr.2)
  have hx (x : G₀) : Boundary.point s α T (Y x) - L (M x) = Boundary.rhs s h α u θ c T x :=
    DFunLike.congr_fun (he c) x
  exact act s α T M Y L (Boundary.rhs s h α u θ c T) R hi hk hv hs hd hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Inverse
end
