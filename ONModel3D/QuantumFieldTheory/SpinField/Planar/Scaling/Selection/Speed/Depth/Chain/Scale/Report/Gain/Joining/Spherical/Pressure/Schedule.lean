module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Envelope
import Mathlib.Tactic.Linarith

/-! The calibration ceiling depends on the lower dimension bound
and is uniform along the stationary arc. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure

open Reference Reference.Tuning Filter Finset Real
open scoped Topology Classical

structure Schedule where
  b : ℝ
  σ : ℝ
  d₀ : ℝ
  r : ℝ
  C : ℝ
  L : ℝ
  H : ℝ
  ε : ℝ
  N : ℝ
  D : ℝ
  scale : 1 < b
  decay : 0 < σ
  exponent : σ < 2*d₀ - 3
  volume : 0 ≤ N
  bounds : Bounds r C L H (b ^ (-d₀)) (b ^ (-σ)) ε

namespace Schedule

variable (a : Schedule) {d : ℝ} {m : ℕ} {Z W Y : ℝ}

def u (d : ℝ) := a.b ^ (-d)

def ρ := a.b ^ (-a.σ)

def fee := a.N * ((a.L+1)*a.H + cost a.C) * a.ε^2

def ceiling := max (max a.N a.D) (max a.fee (cap a.N a.L a.C a.ε a.ρ))

theorem gap (hd : a.d₀ ≤ d) : a.σ < 2*d - 3 := a.exponent.trans_le (by linarith)

theorem estimates (hd : a.d₀ ≤ d) :
    Bounds a.r a.C a.L a.H (a.u d) a.ρ a.ε := by
  have hu : 0 ≤ a.u d := (rpow_pos_of_pos (zero_lt_one.trans a.scale) _).le
  have hm : a.u d ≤ a.u a.d₀ := rpow_le_rpow_of_exponent_le a.scale.le (neg_le_neg hd)
  have ht := a.bounds
  exact { ht with
    source := hu
    shrink := hm.trans ht.shrink
    propagate := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu hm 2)
      (add_nonneg (mul_nonneg (add_nonneg ht.linear zero_le_one) ht.initial)
        (cost_nonneg ht.regular))).trans ht.propagate }

def Compared (d : ℝ) (m : ℕ) (Z W Y : ℝ) : Prop :=
  Y ≤ a.ceiling ∧ Layers m a.ceiling (a.b^3 * a.u d ^ 2) a.ρ Z W Y

theorem compare {V : ℕ → Type*} [∀ j, NormedAddCommGroup (V j)] [∀ j, NormedSpace ℝ (V j)]
    {s : ∀ j, State (V j)} {g : ∀ j, V j →L[ℝ] V j}
    (hd : a.d₀ ≤ d) (h : Trajectory s g m a.r a.C a.L a.H (a.u d) a.ρ a.ε)
    (n : ℕ → ℕ) (P : ∀ j, V j → ℝ)
    (hn : ∀ j ≤ m, (n j:ℝ) ≤ a.N * (a.b^3)^(m-j))
    (hp : ∀ j ≤ m, ∀ x : V j, ‖x‖ ≤ a.r → ∃ D,
      Transfer x (g j) (.id ℝ ℝ) (P j) D a.r a.C a.L)
    (hz : Z = partition m n P (fun j => (s j).X))
    (hw : W = partition m n P (fun j => (s j).B))
    (hy : Y = partition m n P (fun j => (s j).Y)) :
    a.Compared d m Z W Y := by
  have hs := a.estimates hd
  have hb := pow_nonneg (zero_lt_one.trans a.scale).le 3
  obtain ⟨hδ,hρ⟩ := source_exponent a.scale a.decay (a.gap hd)
  have hr := (h.control 0 (Nat.zero_le _)).base
  refine ⟨?_,h.layers hs n P hb hn (fun j hj => hp j hj _ (h.control j hj).base)
    ((le_max_left _ _).trans (le_max_right _ _)) hz hw hy⟩
  rw [hy]
  exact (envelope h hs n P a.volume hb hδ hρ hn
    (fun j hj => hp j hj _ (by rw [norm_zero]; exact (norm_nonneg _).trans hr))).trans
    ((le_max_right _ _).trans (le_max_right _ _))

end Schedule

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure
end
