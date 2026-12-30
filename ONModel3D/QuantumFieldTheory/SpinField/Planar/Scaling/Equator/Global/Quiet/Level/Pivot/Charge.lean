module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Track
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Increment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Cost
import UniqueCFT.Conformal.WordVacuum
import Mathlib.Tactic.Linarith

/-! The charge of a band after one pivot comparison. The fixed
observer consists of the exterior of the arm neighborhood and the
receding part with its short tip removed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot

open Set Metric Loop.Time
open Strong.Opening (frameCharge open_matrix)
open Refined.Cell (Seam)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.Isolated (planeNet_openLimit)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {τ : ℕ → ℝ} {V : Filter Light.Index}
    {D W L R Y A : Set ℂ} {T r l d : ℝ} {b : ℝ≥0∞}

local notation "𝓜" => planeNet G.net

def watch (D W A : Set ℂ) (r l : ℝ) :=
  reserve W (sector D r 0) (sector D r l) A

def sweepCost (x : H) (M : Set ℂ → VonNeumannAlgebra H) (D W A : Set ℂ) (r l : ℝ) :=
  chargeAt x (M (stage D W r l 0)) (M (stage D W r l l)) (M (watch D W A r l))

def tipCost (x : H) (M : Set ℂ → VonNeumannAlgebra H) (R Y A : Set ℂ) (b : ℝ≥0∞) :=
  ∃ S X F J, Chip M S X F J A ∧ Disjoint Y F ∧ R ∩ F = S ∩ F ∧
    frameCharge x M X J (S ∩ A) ≤ b

theorem Track.charge [TopologicalSpace.SeparableSpace H]
    (p : Track D W L R Y r l d) (q : Lower.Source G τ V) (v : Vacuum (ξ T))
    (hr : Corner.Rotations G ξ) (hc : ∀ U, IsOpen U → Set.Nonempty U → Cyclic (𝓜 U) G.vacuum)
    (ho : IsOpen L) (ho' : IsOpen R) (hy : IsOpen Y) (hw : IsOpen W)
    (hb : Bornology.IsBounded R) (he : L ⊆ R) (hd : Disjoint R Y)
    (hs : Seam 𝓜 (frontier W)) (hs' : Seam 𝓜 (frontier (sector D r l)))
    (h : ∀ t ∈ Icc d (l-d), tipCost (ξ T) 𝓜 (swing R t) (swing Y t) A b) :
    chargeAt (ξ T) (𝓜 L) (𝓜 R) (𝓜 Y) ≤
      ENNReal.ofReal (4*d/l) * sweepCost (ξ T) 𝓜 D W A r l + b := by
  have hY : Bornology.IsBounded Y :=
    (isBounded_ball (x := (0:ℂ)) (r := r)).subset fun z hz =>
      mem_ball_zero_iff.mpr (p.band.radius z hz)
  have hm : MonotoneOn (fun t => 𝓜 (stage D W r l t)) (Icc 0 l) :=
    fun _ hi _ hj ht => q.planar.isotone (p.graph.stages p.endTime W hi hj ht)
  have hu : stage D W r l l ⊆ W ∩ sector D r l := fun _ hz => ⟨hz.1.2,hz.2⟩
  unfold sweepCost watch
  refine repeat_increment (P := fun t => 𝓜 (stage D W r l t))
    (Z := 𝓜 (reserve W (sector D r 0) (sector D r l) A)) v p.positive p.during hm
    (q.planar.locality (reserve_apart.mono_left hu))
    (open_matrix q.planar (planeNet_openLimit _) (reserve_open (sector_open p.arc r 0))) ?_
  intro t ht
  obtain ⟨S,X,F,J,c,hf,hf',hcost⟩ := h t ht
  have ht' : t ∈ Icc 0 l := ⟨p.positive.le.trans ht.1,by linarith only [ht.2,p.positive]⟩
  have hk := q.planar.spatial_test (q.circles 1 one_pos) hc (c.side.inter c.hole)
    (c.bounded.subset c.inside)
  have hy' : Disjoint (swing R t) (swing Y t) :=
    Set.disjoint_left.mpr fun _ hn he' => Set.disjoint_left.mp hd hn he'
  have hi := (p.contained _ ht').trans (p.graph.covers p.endTime ht')
  rw [← swing_charge hr v.unit ho ho' hy hb hY he t]
  refine le_trans ?_ (add_le_add le_rfl hcost)
  exact increment (L := swing L t) (N := stage D W r l (t-d)) (E := stage D W r l (t+d))
    (B := sector D r 0) (P := sector D r l) q v (UniqueCFT.Entropy.PulseWord.Algebra.vacuum q.unit) hk c
    (swing_open ho' t) hw (sector_open p.arc _ _) (sector_open p.arc _ _) hs hs'
    hy' hf hf' (fun _ h => he h) (p.equal _ ht') (p.earlier ht) hi (p.later ht)
    (fun _ hz => ⟨hz.1.2,hz.2⟩) (p.paid ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot
end
