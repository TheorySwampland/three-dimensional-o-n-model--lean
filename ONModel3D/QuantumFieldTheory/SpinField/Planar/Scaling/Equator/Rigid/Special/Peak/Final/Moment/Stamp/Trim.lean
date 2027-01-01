module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Stamp.Cut
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Change both outer cutoffs at once. The aperture is enlarged
before this comparison and restored separately on the two windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Stamp

open Real Set Metric Critical NonGaussian Stress.Fixed MeasureTheory Filter
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame cut cut_zero cut_smooth cut_compact CompactSource PositiveSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open QFTInfra.Foundation (Point radius)
open Source.Lattice (Window)
open Source.Insertion (drive driveTest)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {G : Primitive.Control}
    {F : Frame} {w : Window} {A B C D K R L m a q p l M H ρ : ℝ}
    {Y : Shell F.ν A G} {ω f g : Point 2 → ℝ} {c x y z : Point 2}

open Moment.Chart (plain amplitude tail amplitude_pos amplitude_le tail_mem)
open Moment.Trial (SourceData Length Budget)
open Source.Expansion (affine)

open Source.Tail (Mixture Patch)
open Offset (widen)
variable {J : Site → ℝ} {v : ℝ} {i : Fin 3}

variable {T e ε P d κ : ℝ} {n : ℕ} {r : Rates}

variable {μ σ Λ C₀ δ : ℝ}

open Selection.Speed (spacing)
open Stress.Fixed.Construction.Response (mesh mesh_val)
variable {S : LatticeFamily} {p₀ : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p₀ ≠ 0}
    {s : Scene hν hS hp} {O : Set (FieldLaw 2)} {j : Peak.Sample}

variable {Y₀ : Shell ν A G} {N : ℝ}

variable {U V X Z : ℝ}

variable {ℓ : ℝ}

theorem trimmed (h : Report F r M a P ε C K n)
    (he : 0 < ε) (hp : 0 < P) (hp' : 4*P ≤ 1)
    (hc : 1 ≤ C) (hK : 1 ≤ K) (hB : B ∈ Icc (1/2:ℝ) 10)
    (d : Range B 1 L c x (margin r M)) (hl : 10^4 ≤ ℓ) (hu : ℓ^2 ≤ L)
    (hc' : ‖c‖ ≤ ℓ/10^4) (hx : ‖x‖ ≤ ℓ/10^4)
    (s : Shape B 1 L c ω) (hg : Test B x g) (i : Fin 3) :
    let w := band r M
    |read F w ω g i - read F (shrink w ℓ) ω g i| ≤
      trimmedPrice K n*a^2*L^C/ℓ^n := by
  intro w
  have h₀ : 1 ≤ ℓ := by linarith only [hl]
  have h₁ : ℓ ≤ w.L := (le_self_pow₀ h₀ (by decide : (2:ℕ) ≠ 0)).trans
    (hu.trans (((log_le_iff_le_exp (zero_lt_one.trans_le d.size)).mp d.wide).trans h.width))
  have hw (_z : Site) : |(1:ℝ)| ≤ 1 := abs_one.le
  have ho := h.charge B _ _ _ _ d ω g s hg (fun _ => 1) hw i
  have ho' := h.cut ℓ h₀ h₁ B _ _ _ _ d ω g s hg (fun _ => 1) hw i
  simp only [read_one] at ho ho'
  obtain ⟨h₂,h₃,h₄⟩ := truncation hB hl hu hc'
  have ht := (h.packet B d.positive d.small _ _ _ _ d.normalize _ _
    (s.normalize d) (hg.normalize d.positive)).2 rfl (ℓ/B) h₂ h₃ h₄
      (truncation hB hl hu hx).2.2 i
  rw [Unit.read_change d.positive] at ht
  have h₅ := cut_cost hB h₀ d.size hK hp hp' ht
  have hm := cut_error d he hc h₀ hu n a
  exact (error_sub (ho.trans hm) (ho'.trans hm) h₅).trans_eq (by unfold trimmedPrice; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Stamp
end
