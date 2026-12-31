module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu.Compression
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu.Reading
import Mathlib.Tactic.Positivity

/-! Apply the original template coefficients to arbitrary
lists of graph or scalar readings. All constants in the fold
depend only on the fixed template. -/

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

def fold (F : Frame κ) (v : Fin F.ends.count → E) : (κ → ℝ) →L[ℝ] E :=
  ∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) i).smulRight
    (∑ j, F.ends.right i j • v j)

theorem fold_apply (F : Frame κ) (v : Fin F.ends.count → E) (x : κ → ℝ) :
    fold F v x = ∑ i, x i • ∑ j, F.ends.right i j • v j := by
  rw [fold,_root_.sum_apply]
  rfl

theorem fold_bound (F : Frame κ) (B : Fin F.ends.count → ℝ)
    (v : Fin F.ends.count → E) (hv : ∀ i, ‖v i‖ ≤ B i) :
    ‖fold F v‖ ≤ ∑ i, ∑ j, ‖F.ends.right i j‖ * B j := by
  have hB j := (norm_nonneg _).trans (hv j)
  refine (fold F v).opNorm_le_bound (sum_nonneg fun i _ =>
    sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (hB j)) fun x => ?_
  rw [fold_apply,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [norm_smul,mul_comm _ ‖x‖]
  refine mul_le_mul (norm_le_pi_norm x i) ?_ (norm_nonneg _) (norm_nonneg _)
  exact (norm_sum_le _ _).trans (sum_le_sum fun j _ => (norm_smul _ _).le.trans
    (mul_le_mul_of_nonneg_left (hv j) (norm_nonneg _)))

theorem fold_exact (F : Frame κ) {ι : Type} [Fintype ι] (O : E →L[ℝ] ℝ)
    (f : ι → ℝ) (g : Fin F.ends.count → E) (w : ι → Fin F.ends.count → ℝ)
    (he : ∀ j, ∑ a, f a * w a j = O (g j)) (x : κ → ℝ) :
    ∑ a, f a * fold F (w a) x = O (fold F g x) := by
  simp only [fold_apply,map_sum,map_smul,smul_eq_mul,mul_sum,← he]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun a _ => ?_
  ring

variable (h : Room F u η γ)

def graph (r : ℝ) (m j n : ℕ) (y : Fin 2 → Mass F u) :=
  fold F (fun i => wordGraph h (F.ends.inner i) r m j n y)

variable {ι : Type} {l : Filter ι}

theorem graph_limit (M : ι → ℕ) (r : ℝ) (j n : ℕ)
    {w : ι → Fin 2 → Mass F u} {v : Fin 2 → Mass F u}
    (hw : ∀ c, Tendsto (fun i => w i c) l (𝓝 (v c))) (x : κ → ℝ) :
    Tendsto (fun i => graph h r (M i) j n (w i) x - graph h r (M i) j n v x) l (𝓝 0) := by
  simp only [graph,fold_apply,← sum_sub_distrib,← smul_sub]
  have ht := tendsto_finsetSum univ fun a _ =>
    (tendsto_finsetSum univ fun l _ =>
      (word_limit h (F.ends.inner l) M r j n hw).const_smul (F.ends.right a l)).const_smul (x a)
  simpa only [smul_zero,sum_const_zero] using ht

theorem graph_bounded (M : ι → ℕ) (r : ℝ) (j n : ℕ)
    {w : ι → Fin 2 → Mass F u} {v : Fin 2 → Mass F u}
    (hw : ∀ c, Tendsto (fun i => w i c) l (𝓝 (v c))) :
    ∃ C ≥ (0:ℝ), ∀ᶠ i in l, ‖graph h r (M i) j n (w i)‖ ≤ C := by
  let B (l : Fin F.ends.count) :=
    cost F η n (F.ends.inner l) * ∏ i, (‖v ((F.ends.inner l).color i)‖+1)
  let C := ∑ i : κ, ∑ l, ‖F.ends.right i l‖ * B l
  refine ⟨max 0 C,le_max_left _ _,?_⟩
  filter_upwards [eventually_all.mpr fun c => (hw c).norm.eventually_le_const
    (lt_add_one ‖v c‖)] with i hi
  refine le_trans (fold_bound F B _ (fun l => ?_)) (le_max_right _ _)
  refine (word_le h (F.ends.inner l) _).trans (mul_le_mul_of_nonneg_left
    (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => hi _)) ?_)
  exact cost_nonneg _ _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu
end
