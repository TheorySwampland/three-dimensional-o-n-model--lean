module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.TimeFamily
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum.ChartTranslation

/-! Real point words for the cutoff chain. Successive gaps are
later point minus earlier point. The first point has depth t/2. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.Chain

open Rotation OSReconstruction QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror coordinatePacketTransverse
  coordinatePacketTransverse_at_axis coordinatePacketTransverse_at_normal)
open scoped InnerProductSpace

variable {N : ℕ+} {M : MomentFamily N} {K : Rotation.Kernel N}
  {i : Fin 3} {h : Reflected M (coordinateFieldMirror i)} {k : ℕ}

def step (i : Fin 3) (s : ℝ) (y : Plane) := s • axis i + coordinatePacketTransverse i y

@[simp] theorem step_time (i : Fin 3) (s : ℝ) (y : Plane) : step i s y i = s := by
  simp [step,axis]

def planes (k : ℕ) (y : Section43SpatialSpace 2 k) (j : Fin k) : Plane :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun a => y (j,a))

theorem continuous_planes (k : ℕ) : Continuous (planes k) := by
  apply continuous_pi
  intro j
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
    (continuous_pi fun a => (EuclideanSpace.proj (𝕜 := ℝ) (j,a)).continuous)

theorem gaps_eq (τ : Fin k → ℝ) (y : Section43SpatialSpace 2 k) :
    (fun j => step 0 (τ j) (planes k y j)) = (nPointTimeSpatialCLE 2 k).symm (τ,y) := by
  ext j a
  change step 0 (τ j) (planes k y j) a =
    (Fin.cons (τ j) (fun b : Fin 2 => y (j,b)) : Point 2) a
  cases a using Fin.cases with
  | zero => simp
  | succ b =>
    have hb := coordinatePacketTransverse_at_axis 0 (planes k y j) b
    rw [Fin.zero_succAbove] at hb
    simp only [step,Pi.add_apply,Pi.smul_apply,hb,Fin.cons_succ]
    simp [axis,planes]

theorem spaced_translate {x : Config 2 k} {t s : ℝ} (hx : Spaced i t x) (hs : 0 ≤ s)
    (y : Plane) : Spaced i t (fun j => x j + step i s y) := by
  constructor
  · intro j
    simp only [Pi.add_apply,step_time]
    exact (hx.1 j).trans (le_add_of_nonneg_right hs)
  · intro a b hab
    simpa only [Pi.add_apply,add_sub_add_right_eq_sub] using hx.2 a b hab

theorem spaced_prepend {x : Config 2 k} {t : ℝ} (hx : Spaced i t x) (ht : 0 < t) :
    Spaced i t (prepend i t x) := by
  have h0 : prepend i t x 0 i = t/2 := by simp [axis]
  have hs (j : Fin k) : prepend i t x j.succ i = x j i + t := by simp [axis]
  have hgap (j : Fin k) : t ≤ |prepend i t x j.succ i - prepend i t x 0 i| := by
    rw [hs,h0]
    exact le_trans (by linarith [hx.1 j]) (le_abs_self _)
  constructor
  · intro j
    cases j using Fin.cases with
    | zero => exact h0.ge
    | succ j => rw [hs]; linarith [hx.1 j]
  · intro a b hab
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => exact False.elim (hab rfl)
      | succ b => rw [abs_sub_comm]; exact hgap b
    | succ a =>
      cases b using Fin.cases with
      | zero => exact hgap a
      | succ b =>
        rw [hs,hs,add_sub_add_right_eq_sub]
        exact hx.2 a b (fun he => hab (congrArg Fin.succ he))

def points (i : Fin 3) (t : ℝ) (τ : Fin k → ℝ) (y : Fin k → Plane) : Config 2 (k+1) :=
  fun j => diffVarSection 2 k (fun a => step i (τ a) (y a)) j + (t/2) • axis i

theorem section_head (ξ : Config 2 (k+1)) (j : Fin (k+1)) :
    diffVarSection 2 (k+1) ξ j.succ = diffVarSection 2 k (Fin.tail ξ) j + ξ 0 := by
  funext a
  induction j using Fin.induction with
  | zero =>
    rw [diffVarSection_succ]
    simp
  | succ j ih =>
    rw [diffVarSection_succ,Fin.castSucc_succ,ih]
    simp only [Pi.add_apply,diffVarSection_succ,Fin.tail]
    ring

theorem points_nil (i : Fin 3) (t : ℝ) (τ : Fin 0 → ℝ) (y : Fin 0 → Plane) :
    points i t τ y = prepend i t (Fin.elim0 : Config 2 0) := by
  ext j a
  rw [show j = 0 by omega]
  simp [points]

theorem points_cons (i : Fin 3) (t : ℝ) (τ : Fin (k+1) → ℝ) (y : Fin (k+1) → Plane) :
    points i t τ y = prepend i t
      (fun j => points i t (Fin.tail τ) (Fin.tail y) j + step i (τ 0 - t) (y 0)) := by
  funext j
  cases j using Fin.cases with
  | zero =>
    rw [prepend_zero]
    ext a
    simp [points]
  | succ j =>
    rw [prepend_succ,points,section_head]
    have he : Fin.tail (fun a => step i (τ a) (y a)) =
        (fun a => step i (Fin.tail τ a) (Fin.tail y a)) := rfl
    rw [he]
    simp only [points,step,sub_smul]
    abel

theorem points_spaced {t : ℝ} (ht : 0 < t) {τ : Fin k → ℝ} (hτ : ∀ j, t < τ j)
    (y : Fin k → Plane) : Spaced i t (points i t τ y) := by
  induction k with
  | zero =>
    rw [points_nil]
    exact spaced_prepend ⟨fun j => Fin.elim0 j,fun j => Fin.elim0 j⟩ ht
  | succ k ih =>
    rw [points_cons]
    exact spaced_prepend (spaced_translate
      (ih (τ := Fin.tail τ) (fun j => hτ j.succ) (Fin.tail y)) (sub_nonneg.mpr (hτ 0).le) _) ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.Chain
end
