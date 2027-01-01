module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Low.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Low.Screen
import Mathlib.Tactic.Positivity

/-! A patch admits simultaneous estimates from the original and
spatially truncated systems. The two powers in the accounting
precede the requested order of screening. -/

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

structure Admissible (P : Tile) (B ℓ M : ℝ) (p : Point 2) : Prop where
  patch : Patch P.double B
  scale : B = Source.Gate.scale P.t P.s P.u P.center
  small : P.s ≤ 1
  band : B ∈ Icc (1/2:ℝ) 10
  range : Range B 1 (Profile.span P.s) P.originAt (Patch.mark P B) M
  near : dist ((1/4:ℝ) • p) (B • Patch.mark P B) + 1/4 ≤ B
  large : 10^4 ≤ ℓ
  span : ℓ^2 ≤ Profile.span P.s
  source : ‖P.originAt‖ ≤ ℓ/10^4
  probe : ‖Patch.mark P B‖ ≤ ℓ/10^4
  settings : ∀ x : Point 2, ‖x‖ ≤ 1 →
    Model.Settings P.t P.u P.s ℓ P.side (P.source x)

structure Normal (D E : ℝ) : Prop where
  model : Budget Model.value 8 4 D
  constant : 1 ≤ D
  length : 1 ≤ E
  directions : ∀ {P : Tile} {B}, Patch P.double B →
    B = Source.Gate.scale P.t P.s P.u P.center →
    ∀ x : Point 2, ‖x‖ ≤ 1 → Final.Moment.Directions 14 E B (P.family x)

theorem normal : ∃ D E : ℝ, Normal D E := by
  obtain ⟨D,hD,h⟩ := compact Model.regular 8 4
  obtain ⟨E,hE,k⟩ := Tile.directions 14
  exact ⟨D,E,h,hD,hE,k⟩

def Account (F : Frame) (w : Window) (D J K a M Y Z : ℝ) (m : ℕ) :=
  ∀ {P : Tile} {B ℓ : ℝ} {p : Point 2}, Admissible P B ℓ M p → D ≤ ℓ →
    Trial P F w ℓ B p D (J*a^2*Profile.span P.s^Y/ℓ^m) (K*a^2*ℓ^Z)

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {ψ : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : ψ ≠ 0}
    {s₀ : Scene hν hS hp} {r₀ : Rates} {O U : Set (FieldLaw 2)}
    {Y₀ Z₀ J₀ N₀ N₁ ξ η : ℝ}

theorem account (hd : Normal D E)
    (h : Final.Moment.TrimError s₀ r₀ O m E Y₀ J₀ N₀ ξ)
    (k : Final.Moment.ShortEstimate s₀ r₀ U D Z₀ K N₁ η)
    (z : Peak.Sample) (hz : s₀.Valid z)
    (ho : ∀ t ∈ Icc z.L z.R, series ν S ψ t ∈ O)
    (hu : ∀ t ∈ Icc z.L z.R, series ν S ψ t ∈ U)
    (hn : N₀ ≤ z.depth) (hm : N₁ ≤ z.depth) (hξ : z.ν ≤ ξ) (hy : z.ν ≤ η)
    (ha : IsBoundedObservable (s₀.frame r₀ z.L z.R z.j).A) :
    Account (s₀.frame r₀ z.L z.R z.j) (s₀.window r₀ z.L z.R z.j) D J₀ K
      (s₀.size z) (r₀.b_f*s₀.depth z.L z.R z.j/100) Y₀ Z₀ m := by
  intro P B ℓ p e hl
  have hr := Tile.single e.patch
  refine ⟨hν,?_,ha,exp_pos _,hr.curve,e.band,e.near,hd.model,hd.constant,hl,e.settings,?_,?_⟩
  · simp only [Scene.frame,Scene.window,Window.shrink]
    positivity
  · intro Ω hΩ h₁ h₂ g hg i j hj V hv
    exact k z hz hu hm hy _ e.band _ _ _ e.range _ e.large e.span e.source e.probe
      Ω g hΩ h₁ h₂ hg i j hj V hv
  intro x hx g hg i j hj V hv
  have hh (v : Point 2) (hv : ‖v‖ ≤ 1) := Tile.family_shape e.patch e.scale hx hv
  simp only [width_one hr.curve e.small] at hh
  have hb := h z hz ho hn hξ _ e.band _ _ _ e.range _ e.large e.span
    e.source e.probe _ g (Tile.family_smooth hr.curve x) hh
    (hd.directions e.patch e.scale x hx) hg i j hj V hv
  let F := s₀.frame r₀ z.L z.R z.j
  have he (w : Window) :
      (fun v => Final.Moment.read F w (P.family x v) g i) =
        fun v => read P F w i g (x+v) := rfl
  rw [he,he,iteratedFDeriv_comp_add_left,iteratedFDeriv_comp_add_left,add_zero] at hb
  exact hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low
end
