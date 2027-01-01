module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Central.Screen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Central.Region
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A virtual larger window provides the lower bound up to the rim of each
truncated source. Enlarge the screening price to the common tariff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Central

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame PositiveSource)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Strong (Placement)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {s : Scene hν hS hp} {z : Peak.Sample} {r : Rates} {m : ℕ}
    {F : Frame} {w : Window} {B C R A b σ v K M : ℝ} {f : Point 2 → ℝ}

open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Rate Pricing Edge cut cut_zero cut_mem cut_one)
open Equator.Quiet.Profile.Price (Paid)
open Equator.Quiet.Profile.Transport
open QFTInfra.LatticeMaximalCorrelation (shift shift_zero)
open Source.Representation
open Source.Expansion (Schedule affine Series actual corrected)
open Source.Insertion (cov)
open Source.Lattice (siteAt)

variable {q t l a d u H L E J N : ℝ} {x : Point 2} {g ω : Point 2 → ℝ}
    {Y Z : Observable} {j : Site}

open Peak Peak.Curvature
variable {δ C₀ γ : ℝ} {G : Rig ν}
variable {β : ℝ}

def Safe (F : Frame) (w : Window) (R β C : ℝ) :=
  ∀ R' ≥ R, ∀ A ≥ (1:ℝ), R'*A ≤ w.f →
    ∀ B f, PositiveSource f B → (∀ y, ‖y‖ ≤ 6*R'*A → β ≤ f y) →
      Placement F A R' β C 4096 f

theorem lower (h : Floor F.ν β) (hr : 1 ≤ R) (ha : 1 ≤ A)
    (hv : v ∈ Icc (0:ℝ) 1) (hs : 0 ≤ σ) (he : σ*(R*A)^2 ≤ 1) (y : Point 2)
    (hy : ‖y‖ ≤ 6*R*A) : β ≤ profile F (6*R*A) v σ y := by
  let w : Window := ⟨0,0,0,0,12*R*A⟩
  have hp := one_le_mul_of_one_le_of_one_le hr ha
  have hl := h (F := F) (w := w) rfl hr ha le_rfl hv hs he y hy
  rw [field_eq,profile,Pi.mul_apply,cut_one
    (show 0 < w.f by dsimp [w]; linarith only [hp])
    (show ‖y‖ ≤ w.f by dsimp [w]; linarith only [hp,hy]),one_mul] at hl
  rw [profile,Pi.mul_apply,cut_one (by linarith only [hp] : 0 < 6*R*A) hy,one_mul]
  exact hl

theorem Safe.screen (h : Safe F w R β C) (hb : Floor F.ν β) (hR : 1 ≤ R) (hk : C ≤ K)
    (G : Rig F.ν) {R' : ℝ} (hr : R ≤ R') (ha : 1 ≤ A) (hh : R'*A ≤ w.f)
    (hv : v ∈ Icc (0:ℝ) 1) (hs : 0 ≤ σ) (he : σ*(R'*A)^2 ≤ 1) :
    Placement F A R' β K 4096 (profile F (6*R'*A) v σ) := by
  have hp := hR.trans hr
  have hu := one_le_mul_of_one_le_of_one_le hp ha
  have ht : 1 ≤ 6*R'*A := by linarith only [hu]
  have hi : 0 ≤ σ := hs
  have hσ : σ ≤ 1 :=
    (le_mul_of_one_le_right hs (one_le_pow₀ hu (n := 2))).trans he
  obtain ⟨h₁,h₂,⟨i,n,hi',hn,h₃⟩,h₄⟩ := h _ hr _ ha hh _ _
    (profile_local G ht hv ⟨hi,hσ⟩).source (lower hb hp ha hv hs he)
  refine ⟨h₁,h₂,⟨i,n,hi',hn,h₃.mono (fun _ hx => ?_)⟩,h₄⟩
  exact Source.Strong.screened_mono hx (div_le_div_of_nonneg_right hk
    (pow_nonneg (zero_le_one.trans hp) _))

theorem Tariff.mono (h : Tariff G K) (he : K ≤ C) : Tariff G C :=
  ⟨h.unit.trans he,h.field.trans he,h.scalar.trans he,h.spin.trans he,h.bare.trans he,
    h.pole.trans he,h.radius.trans he,h.change.trans he,h.pack.trans he,h.pair.trans he,
    h.slope.trans he,h.shift.trans he,h.source.trans he,h.margin.trans he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Central
end
