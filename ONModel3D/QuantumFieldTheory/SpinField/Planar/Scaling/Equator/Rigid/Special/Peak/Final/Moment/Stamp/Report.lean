module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Stamp.Run
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Stamp.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Shell.Choice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The visit geometry and scalar estimates are uniform over the
physical chart. The remaining rate dependence is separated from
the transfer of prices back to the original frame. -/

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

variable {U V : ℝ}

structure Report (F : Frame) (r : Rates) (M a P ε C K : ℝ) (n : ℕ) : Prop where
  domain : 5 ≤ margin r M
  width : exp (margin r M) ≤ (band r M).L
  packet : ∀ B > (0:ℝ), |log B| ≤ margin r M →
    Gain (Unit.frame F B) (Unit.window B (changed (band r M) r M B))
      n (Unit.total a B P) (margin r M) ε C K
  charge : ∀ B, Sound F (band r M) r M a B (exponent n ε)
  cut : ∀ ℓ ≥ (1:ℝ), ℓ ≤ (band r M).L → ∀ B,
    Sound F (shrink (band r M) ℓ) r M a B (exponent n ε)

def Effective (s : Scene hν hS hp) (r : Rates) (O : Set (FieldLaw 2)) (n : ℕ) (P ε C K : ℝ) :=
  s.Deep fun z => (∀ t ∈ Icc z.L z.R, series ν S p₀ t ∈ O) →
    Report (s.frame r z.L z.R z.j) r (s.depth z.L z.R z.j) (s.size z) P ε C K n

def Uniform (s : Scene hν hS hp) :=
  ∃ C₀ ≥ (1:ℝ), ∃ ε > (0:ℝ), ∃ C ≥ (1:ℝ), ∀ n : ℕ,
    ∃ δ ∈ Ioc (0:ℝ) 1, ∃ O : Set (FieldLaw 2), IsOpen O ∧ s.F ⊆ O ∧
      ∀ κ > (0:ℝ), ∀ r : Rates, s.Room r δ C₀ →
        ∃ P > (0:ℝ), 4*P ≤ κ ∧ ∃ K ≥ (1:ℝ), Effective s r O n P ε C K

def Model (s : Scene hν hS hp) (Y : Shell ν A s.initial.g) (O : Set (FieldLaw 2))
    (n : ℕ) (e ε C P D K N : ℝ) :=
  ∀ (F : Frame) (h : ν = F.ν) (w : Window) (M a q l d : ℝ),
    N ≤ M → 5 ≤ d → Packet F (Eq.mp (congrArg (fun μ => Shell μ A s.initial.g) h) Y) w M a q P D l →
    Widths w s.initial.g Y.μ e d M → Drift F M a P D →
    Shelter.Visit ν S p₀ O F w.f → Gain F w n a d ε C K

variable {Y' : Shell ν A s.initial.g}

theorem report (hk : Optics.Constants ν U) (hA : plain U+1 ≤ A) (hB : 13568 ≤ A)
    (hD : Offset.Delta Y' T) (hT : 1 ≤ T) (hp' : P ≤ 1)
    (h : Fine r s.initial.g Y'.μ e Y'.σ (exponent n ε))
    (hs : Model s Y' O n e ε C P D K N)
    (hz : ∀ t ∈ Icc j.L j.R, series ν S p₀ t ∈ O)
    (ht : Stage Y' r U D T N (s.depth j.L j.R j.j))
    (hr : Run (s.frame r j.L j.R j.j) Y' r (s.size j) j.ν P e D (s.depth j.L j.R j.j)) :
    Report (s.frame r j.L j.R j.j) r (s.depth j.L j.R j.j) (s.size j) P ε C K n := by
  let M := s.depth j.L j.R j.j
  have hm : 0 ≤ M := h.sufficient ht.domain
  obtain ⟨hw,hd⟩ := hr.original (h.stages hm).1
  have ho := opening ht h hp' hD hT hk hA hB (hole_eq s r j) hw hd
  refine ⟨ht.domain,?_,?_,ho.sound,fun ℓ hℓ hl => (ho.smaller hℓ hl).sound⟩
  · apply exp_le_exp.mpr
    change r.b_f*M/100 ≤ r.b₄*M
    linarith only [mul_le_mul_of_nonneg_right h.width hm,mul_nonneg h.field.le hm]
  intro B hb hh
  rw [changed_unit hb]
  obtain ⟨hu,hw',hd'⟩ := hr B hb hh
  exact hs _ rfl _ _ _ _ _ _ ht.start ht.domain hw' hu hd' (visit h hz ht.domain hb hh)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Stamp
end
