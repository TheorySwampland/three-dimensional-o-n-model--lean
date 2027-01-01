module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Holes
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Far.Polynomial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Chart.Oscillation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Use the magnetic chart to pay the source tail and the variation across one smoothing cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut kernel)
open Selection.Speed (spacing)
open QFTInfra.Foundation (Point radius)
open QFTInfra.LatticeMaximalCorrelation (shift shift_smul)
open Source.Lattice (Window)
open Source.Insertion (cov drive bulk)
open scoped Topology

variable {F G : Frame} {X Y : Observable} {u v t s a b c d L R : ℝ} {w : Window}
    {x y : Point 2} {z : Site} {f g ω ψ : Point 2 → ℝ}

open WallFilter (m Polar Reading)
open Equator.Quiet.Profile.Insertion (Rate Pricing PositiveSource)
variable {M K H J α ε q l b₁ n : ℝ}

open Price (Paid Packing bundle Hole)
open Single
open Stress.Fixed.Gap
open Stress.Fixed.Construction.WallGate
open Equator.Quiet.Profile.Insertion (CompactSource)
variable {ν : Construction.Mesh.Grid.Law} {i : ℕ} {Z W D U : Finset Site}
    {p₀ p₁ h₀ : Site → ℝ} {C B r : ℝ}

open Source.Expansion (raw)
variable {ι : Type} {b₀ : ι → Hole} {I : Finset ι} {η : ℝ}

open Equator.Quiet.Profile.Insertion (Edge cut_mem cut_zero cut_one)
variable {δ ρ τ σ D₀ : ℝ} {w' : Window}

open Source.Lattice (scalePrice Units chartDecay sourcePrice fieldCost chartDecay_pos sourcePrice_pos)

theorem field_eq (F : Frame) (w : Window) (σ : ℝ) (y : Point 2) :
    Single.field F w 0 σ 0 y = F.source (cut w.f) (Source.Motion.lengthLog 0 σ 0 0) y := by
  change Far.field F w.f 0 σ 0 y = _
  rw [Far.field_eq,add_zero]

theorem field_extinct (h : 1 ≤ w.f) (hr : 4*w.f ≤ R) (x : Point 2) (hx : ‖x‖ > R) :
    Single.field F w 0 σ 0 x = 0 := by
  rw [field_eq,Frame.source,cut_zero (zero_lt_one.trans_le h) (hr.trans hx.le),zero_mul]

theorem joint_price (hu : Units 0 σ 0 0 K) (hb : scalePrice F.ν H) (hc : 0 ≤ C) (hj : 0 < J) :
    sourcePrice H K + fieldCost K H C J ≤ Far.coefficient H C J*K^20 ∧
    0 ≤ fieldCost K H C J := by
  have hs := sourcePrice_pos hb.1 hu.one
  have hn := zero_le_one.trans (Source.Lattice.lengthCost_one hu.one)
  have he : 0 ≤ fieldCost K H C J := by unfold fieldCost; positivity
  exact ⟨(le_mul_of_one_le_right (add_nonneg hs.le he)
    (one_le_rpow (by norm_num) (by norm_num))).trans (Far.field_cost hu.one hc hj.le H),he⟩

theorem oscillation (hu : Units 0 σ 0 0 K) (hb : scalePrice F.ν H)
    (hv : IsFreeBoundaryState betaChi F.ν)
    (hc : ∀ t, |codim F.ν t| ≤ C) (he : Edge J) (hj : 0 < J) (hw : 1 ≤ w.f)
    (hh : Far.coefficient H C J*K^20 ≤ L) (hρ : ρ ≤ 1) (hxy : dist x y ≤ ρ) :
    |Single.field F w 0 σ 0 x - Single.field F w 0 σ 0 y| ≤ L*ρ := by
  rw [field_eq,field_eq]
  obtain ⟨hp,hf⟩ := joint_price hu hb ((abs_nonneg _).trans (hc 0)) hj
  have hs := (le_add_of_nonneg_left (sourcePrice_pos hb.1 hu.one).le).trans (hp.trans hh)
  exact (hu.field_lipschitz hv hb hc he hj hw (hxy.trans hρ)).trans
    (mul_le_mul ((mul_le_of_le_one_right hf ((Source.Lattice.chartDecay_le y).trans
      (Source.Decay.unit y))).trans hs) hxy dist_nonneg (hf.trans hs))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
