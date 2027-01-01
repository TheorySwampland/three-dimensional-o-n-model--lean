module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Low.Testing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Estimate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A local test may be transported to a finite spatial truncation,
and all its coordinate derivatives retain the same estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Source.Motion
open Source.Gate (width_pos)
open scoped Topology

variable {s t u h R q r L ℓ C K ε a : ℝ} {x : Point 2} {m : ℕ}

open Equator.Quiet.Profile.Insertion (Frame)
open scoped BoundedContinuousFunction ContDiff

variable {P T : Tile} {B D A E : ℝ} {p : Point 2} {X Y : Tile.Family}
    {F : Frame} {w : Source.Lattice.Window} {W Z : Point 2 → ℝ}

open Critical NonGaussian Stress.Fixed
open Source.Lattice (Window)
open Final.Moment (Test Shape Range shrink)
open Leibniz (Bounded)

variable {H M : ℝ}

structure Trial (P : Tile) (F : Frame) (w : Window) (ℓ B : ℝ) (p : Point 2)
    (D A H : ℝ) : Prop where
  law : IsFreeBoundaryState betaChi F.ν
  space : 0 < F.ρ
  bounded : IsBoundedObservable F.A
  field : 0 < w.f
  positive : 0 < P.s
  unit : B ∈ Icc (1/2:ℝ) 10
  near : dist ((1/4:ℝ) • p) (B • Patch.mark P B) + 1/4 ≤ B
  regular : Budget Model.value 8 4 D
  constant : 1 ≤ D
  wide : D ≤ ℓ
  settings : ∀ x : Point 2, ‖x‖ ≤ 1 →
    Model.Settings P.t P.u P.s ℓ P.side (P.source x)
  short : Model.Price F w B (Patch.mark P B) D H ℓ
  trim : ∀ x : Point 2, ‖x‖ ≤ 1 → ∀ g : Point 2 →ᵇ ℝ,
    Test B (Patch.mark P B) g → ∀ i (j : ℕ), j ≤ 6 →
    ∀ V : Fin j → Point 2, (∀ l, ‖V l‖ ≤ 1) →
      |iteratedFDeriv ℝ j (read P F w i g) x V -
        iteratedFDeriv ℝ j (read P F (shrink w ℓ) i g) x V| ≤ A

theorem measure_eq (P : Tile) (F : Frame) (w : Window) (ℓ : ℝ) (i : Fin 3)
    (x : Point 2) (g : Point 2 →ᵇ ℝ) (j : ℕ) :
    iteratedFDeriv ℝ j (Model.measured F w P.t P.u P.s ℓ P.side (P.source x) g i) 0 =
      iteratedFDeriv ℝ j (read P F (shrink w ℓ) i g) x := by
  have he : Model.measured F w P.t P.u P.s ℓ P.side (P.source x) g i =
      fun v => read P F (shrink w ℓ) i g (x+v) := by
    funext v
    simp only [Model.measured,read,Tile.source,smul_add,add_assoc]
  rw [he,iteratedFDeriv_comp_add_left,add_zero]

namespace Trial

variable (b₀ : Trial P F w ℓ B p D A H)
include b₀

theorem smooth : P.FixedSmooth F w :=
  Tile.fixed_regular b₀.law b₀.space b₀.bounded b₀.field b₀.positive

theorem price : Price P F w (1/4) p (40*(A+H)) := by
  intro i x hx g hg
  have ht := test b₀.unit b₀.near g hg
  refine transfer (read_smooth b₀.smooth _ _) (reading_scaled _ _ _ _ _) ?_
  intro j hj V hv
  have he := b₀.trim x hx _ ht i j hj V hv
  have hh := (b₀.settings x hx).bound (w := w)
    b₀.law b₀.space b₀.bounded b₀.unit b₀.regular b₀.constant b₀.wide
    b₀.short _ ht i j hj V hv
  rw [measure_eq] at hh
  rw [abs_le] at he hh ⊢
  constructor <;> linarith only [he,hh]

theorem difference {B' A' : ℝ}
    (b₁ : Trial T F w ℓ B' p D A' H)
    (ht : T.t = P.t) (hu : T.u = P.u) (ha : T.side = P.side)
    (hc : T.center = P.center) (hs : T.s ≤ P.s) :
    Difference P T F w (1/4) p (40*(A+H*(10000*P.s*ℓ^2)+A')) := by
  intro i x hx g hg
  have hf := read_smooth b₀.smooth i (shrinkTest g)
  have hf' := read_smooth b₁.smooth i (shrinkTest g)
  refine transfer (hf.sub hf') ?_ ?_
  · rw [reading_scaled P,reading_scaled T,← smul_sub]
    rfl
  refine bounded_diff hf hf' ?_
  intro j hj V hv
  have h₁ := test b₀.unit b₀.near g hg
  have h₂ := test b₁.unit b₁.near g hg
  have he := b₀.trim x hx _ h₁ i j hj V hv
  have he' := b₁.trim x hx _ h₂ i j hj V hv
  have hh := (b₀.settings x hx).difference b₀.law b₀.space b₀.bounded
    ⟨b₁.positive,hs⟩ b₀.unit b₀.regular b₀.constant b₀.wide b₀.short _ h₁ i j hj V hv
  have hv' := measure_eq T F w ℓ i x (shrinkTest g) j
  have hz : T.source x = P.source x := by rw [Tile.source,Tile.source,hc,ha]
  rw [hz,ht,hu,ha] at hv'
  rw [measure_eq,hv'] at hh
  rw [abs_sub_comm] at he'
  exact (abs_sub_le _ _ _).trans (add_le_add
    ((abs_sub_le _ _ _).trans (add_le_add he hh)) he')

end Trial
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low
end
