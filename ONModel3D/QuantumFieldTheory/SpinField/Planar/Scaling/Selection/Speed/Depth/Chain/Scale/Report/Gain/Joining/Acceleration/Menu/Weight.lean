module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu.Fold
import Mathlib.Tactic.Positivity

/-! Use the same normalization on each magnetic letter and
its compressed graph. The scalar word reads only the selected
child sites, all belonging to the inner half-box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu

open Filter
open scoped Topology

open Critical Network Network.Flow
open Network.Flow.Slot (Mass Room Placement Local scale)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root (embed nearest phase phase_mem)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Recovery.Layer.Match
open Letter.Period.Magnetic.Packing (Grid)
open Letter.Period.Magnetic.Placement (Layout)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u γ r : ℝ} {η : Wide} {h : Room F u η γ}
    {m j n : ℕ}

variable {A : Type} [Fintype A] {Δ σ : ℝ}

open Recovery.Letter (Word)
open Finset
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ]

namespace Signal

variable (s : Signal A F u Δ σ)

def units (F : Frame κ) (j n : ℕ) (Δ : ℝ) :=
  unitFactor F j n Δ * F.ends.unit.val^Δ

def vector (j n b k : ℕ) (c : Fin 2) :=
  units F j n Δ • s.piece b k c

def scalar (j n b k : ℕ) (c : Fin 2) (a : A) :=
  units F j n Δ * s.factor b k * s.mark c a

def weight (r : ℝ) (m j n b k : ℕ) (p : Flow.Pattern) (w : Word A m) :=
  ∏ a, s.scalar j n b k (p.color a) (w (picked r (scale F j).val m (p.point a)))

variable (h : Room F u η γ) (c : Placement F u)

def Leg : Prop :=
  ∀ a, s.R.leg a s.R.base = F.ends.unit.val^(-Δ) • Slot.point η (h.centerLeg c a)

omit [Fintype κ] in
theorem vector_limit {ι : Type} {l : Filter ι} {b k : ι → ℕ}
    (hb : Tendsto b l atTop) (hk : Tendsto k l atTop) (hl : s.Leg h c) (j n : ℕ) (a : Fin 2) :
    Tendsto (fun i => s.vector j n (b i) (k i) a) l (𝓝 (pure h c j n Δ a)) := by
  have hp := F.ends.unit.property
  have ht := (s.shrinks hb hk a).const_smul (units F j n Δ)
  rw [hl a,smul_smul,units,mul_assoc,Real.rpow_neg hp.le,
    mul_inv_cancel₀ (Real.rpow_pos_of_pos hp Δ).ne',mul_one] at ht
  exact ht

def reading (r : ℝ) (m j n b k : ℕ) : Reading A m (m-m/2) (κ → ℝ) (Mass F u) where
  graph := graph h r m j n (s.vector j n b k)
  probe w := fold F (fun a => s.weight r m j n b k (F.ends.inner a) w)
  inside w v he := by
    have hu (z : Point 2) : w (node m z) = v (node m z) := by
      apply he
      rw [Nat.sub_sub_self (Nat.div_le_self m 2)]
      exact node_inside _ _
    simp only [weight,picked,hu]

theorem witness (r : ℝ) (m j n b k : ℕ) (f : Word A m → ℝ) (O : Mass F u →L[ℝ] ℝ)
    (he : ∀ a, ∑ w, f w * s.weight r m j n b k (F.ends.inner a) w =
      O (wordGraph h (F.ends.inner a) r m j n (s.vector j n b k))) (x : κ → ℝ) :
    ∑ w, f w * (s.reading h r m j n b k).probe w x =
      O ((s.reading h r m j n b k).graph x) :=
  fold_exact F O f _ (fun w a => s.weight r m j n b k (F.ends.inner a) w) he x

end Signal
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu
end
