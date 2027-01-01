module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Stamp.Point
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! For a fixed rate vector a single deep visit supplies the adjusted
packet and magnetic drift in every admissible unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Stamp

open Real Set Metric Critical NonGaussian Stress.Fixed MeasureTheory Filter
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame cut cut_zero cut_smooth cut_compact CompactSource PositiveSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open QFTInfra.Foundation (Point radius)
open Source.Lattice (Window)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {G : Primitive.Control}
    {F : Frame} {w : Window} {A B C D K R L m a q p l M H ρ : ℝ}
    {Y : Shell F.ν A G} {ω f g : Point 2 → ℝ} {c x y z : Point 2}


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

def Run (F : Frame) (Y : Shell F.ν A G) (r : Rates) (a q p e C M : ℝ) :=
  ∀ B > (0:ℝ), |log B| ≤ margin r M →
    Widths (shifted r M B) G Y.μ e (margin r M) (M/2) ∧
    Packet (Unit.frame F B) Y (shifted r M B) (M/2) (Unit.total a B p) q p C (small r M B) ∧
    Drift (Unit.frame F B) (M/2) (Unit.total a B p) p C

theorem Run.large (h : Run F Y r a q p e C M) (hd : C ≤ D) :
    Run F Y r a q p e D M := by
  intro B hb he
  obtain ⟨w,t,v⟩ := h B hb he
  exact ⟨w,larger t hd,larger_drift v t.slice.size hd⟩

theorem Run.original (h : Run F Y r a q p e C M) (hd : 0 ≤ margin r M) :
    Packet F Y (band r M) (M/2) a q p C (band r M).v ∧ Drift F (M/2) a p C := by
  obtain ⟨_,hp,hq⟩ := h 1 one_pos (by rwa [log_one,abs_zero])
  exact ⟨one_packet hp,one_drift hq⟩

variable {Y' : Shell ν A s.initial.g}

theorem run (h : Fine r s.initial.g Y'.μ e σ Λ) (hp' : 0 < P) :
    ∃ C ≥ (1:ℝ), s.Deep fun z =>
      let M := s.depth z.L z.R z.j
      let F := s.frame r z.L z.R z.j
      Run F Y' r (s.size z) z.ν P e C M := by
  obtain ⟨C,hC,hc⟩ := physical (H₀ := Y') h.toSetup hp'
  obtain ⟨D,hD,η,hη,N,hd⟩ := Parameter.drift s r 1 (mul_pos two_pos hp') hp'
  obtain ⟨ξ,hξ,L,hl⟩ := hc 0
  refine ⟨max C D,hC.trans (le_max_left ..),min ξ η,lt_min hξ hη,max L N,?_⟩
  intro z hz hn hv
  let M := s.depth z.L z.R z.j
  obtain ⟨hm,hw⟩ := hl z hz ((le_max_left ..).trans hn) (hv.trans (min_le_left ..))
  have he := hd z hz ((le_max_right ..).trans hn) (hv.trans (min_le_right ..))
  intro M₀ F B hb ht
  have ht' := ht.trans (h.stages (by linarith only [hm] : 0 ≤ M)).2.2.2
  obtain ⟨hh,hp⟩ := hw B hb ht
  have hg := drift hν hp.slice.size (he B hb ht')
  exact ⟨hh,larger hp (le_max_left ..),larger_drift hg hp.slice.size (le_max_right ..)⟩

theorem deep_event (s : Scene hν hS hp) {Q : ℝ → Prop} (hQ : ∀ᶠ M in atTop, Q M) :
    s.Deep fun z => Q (s.depth z.L z.R z.j) := by
  apply s.deep
  intro z hz ht _
  exact (Peak.Curvature.tendsto_atStep hz ht).eventually hQ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Stamp
end
