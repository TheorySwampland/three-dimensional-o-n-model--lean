module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Arena
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Verify the margins needed on the initial annulus and on every
annulus restarted at the common jump depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice

open Finset StatisticalMechanics
open Experiment (Layout)
open Layer (Issue)
open Layer.Issue (source)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical

variable {m n ℓ N R : ℕ} {L : Layout m}
    {i j : L.Index} {a b : ℕ}

open Stress.Fixed.Gap.Screen.Grid (mem_move_box)
open Stress.Fixed.Construction.Mesh.Root.Block (tile index index_mem mem_tile center)
open Frontier.Letter.Physical (daughter Descends mem_below)
open Layer (Below)
variable {x y z : Site} {r : ℝ} {o : Space}
    {d : ℕ} {t : ↥L.nodes}

open Layer (Sensor Spot Pixel)
variable {σ : Sensor L} {v : ℕ} {p : Issue L n}

open Layer.Sensor (pins children)
open Layer (Room)
open Layer.Spot (Fits)
variable {mask : Issue L n → Prop}
    {u w : Query L n ℓ N v R o}

variable {r₀ k m₀ : ℕ} {α δ β : ℝ}
    {D : Frontier.Layout (Query L n ℓ N v R o)}

namespace Scene

open March (Zone Inside Legal Closed)
open Layer (Position Station)
open Layer.Spot (panel station)

variable {g : Scene L ℓ N v R o σ}

    {Z : Zone (g.mesh mask).balls} {hs : Sweep.State (Query L n ℓ N v R o)}
    {l : ℝ} {c : L.Index → Space}

theorem budget (g : Scene L ℓ N v R o σ) (n m₀ : ℕ) :
    5*R ≤ span R (ranks n R) m₀ := by
  have hk : 1 ≤ (ranks n R:ℝ) := Nat.one_le_cast.mpr (rank_count n g.large).1
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity :
    (0:ℝ) ≤ 3*(ranks n R:ℝ)*(5000*R)) (one_le_pow₀ (by norm_num)))
  linarith only [mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α := ℝ) R),
    Nat.cast_nonneg (α := ℝ) R]

theorem payment (g : Scene L ℓ N v R o σ) (mask : Issue L n → Prop) (m₀ : ℕ)
    (u : Query L n ℓ N v R o) (hu : L.level (source u.val) ≤ a) :
    (g.mesh mask).radius u ≤ span R (ranks n R) m₀ * size m ℓ N a :=
  (le_mul_of_one_le_right ((g.mesh mask).balls.positive u).le
    (one_le_pow₀ (n := m₀+1) (by norm_num : (1:ℝ) ≤ 256))).trans
      (((g.mesh mask).span_le m₀ u).trans
        (mul_le_mul_of_nonneg_left ((size_strict g.positive).monotone hu)
          ((by positivity : 0 ≤ 5*(R:ℝ)).trans (g.budget _ _))))

def initial (g : Scene L ℓ N v R o σ) (mask : Issue L n → Prop) (m₀ : ℕ)
    (use : Query L n ℓ N v R o → Prop) (hu : ∀ p h, use ⟨.inl p,h⟩) :
    Arena g mask (outer (g.mesh mask).balls use o v (span R (ranks n R) m₀)) N where
  top := le_rfl
  active u _ := u.property.1
  pixels := hu
  halo := span R (ranks n R) m₀ * size m ℓ N N
  slack := mul_le_mul_of_nonneg_right (g.budget _ _) (size_pos ..).le
  paid u _ := g.payment mask _ u u.property.1
  within := by
    simp only [outer,scope,size_self,dist_self]
    linarith only [g.budget n m₀,Nat.cast_nonneg (α := ℝ) R]

def reenter (g : Scene L ℓ N v R o σ) (mask : Issue L n → Prop)
    (hd : Jump m R (ranks n R) m₀ d) (u : Query L n ℓ N v R o)
    (hu : d ≤ L.level (source u.val)) :
    Arena g mask ((g.mesh mask).middle
      (fun w => L.level (source w.val) + d ≤ L.level (source u.val)) u)
      (L.level (source u.val)-d) where
  top := (Nat.sub_le _ _).trans u.property.1
  active _ hw := Nat.le_sub_of_add_le hw
  pixels _ _ := by change 0+d ≤ _; rw [zero_add]; exact hu
  halo := span R (ranks n R) m₀ * size m ℓ N (L.level (source u.val)-d)
  slack := mul_le_mul_of_nonneg_right (g.budget _ _) (size_pos ..).le
  paid w hw := g.payment mask _ _ (Nat.le_sub_of_add_le hw)
  within := by
    let j := L.level (source u.val)
    have hh := hd.small (ℓ := ℓ) (N := N) g.positive g.large (Nat.sub_add_cancel hu).le
    have hs := (spacing_small (pow_pos g.large 2) ((g.mesh mask).limit_pos u)).2
    change spacing (2*(R*size m ℓ N j)/3) (R^2) ≤ 2*(R*size m ℓ N j)/3/100 at hs
    have h := hh.trans hs
    have he := mul_le_mul_of_nonneg_left
      (size_ratio (ℓ := ℓ) (N := N) g.positive (Nat.sub_lt (hd.positive.trans_le hu) hd.positive))
        (Nat.cast_nonneg (α := ℝ) R)
    have hm : dist o (point L ℓ N (source u.val)) ≤ scope v R (size m ℓ N j) := u.property.2
    change dist o (point L ℓ N (source u.val)) + 19*(R*size m ℓ N j)/30 +
      span R (ranks n R) m₀ * size m ℓ N (j-d) ≤ scope v R (size m ℓ N (j-d))
    unfold scope at hm ⊢
    dsimp [j] at hm h ⊢
    linarith only [hm,h,he,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) R) (size_pos m ℓ N (L.level (source u.val))).le]

end Scene

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
