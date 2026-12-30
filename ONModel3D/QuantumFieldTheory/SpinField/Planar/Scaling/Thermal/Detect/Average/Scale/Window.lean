module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Complete
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Prefix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Exit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Resolution
import Mathlib.Tactic.Linarith

/-! Actual trial windows and the common parent grid, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan Scaling.Equator.Window.Ramp.Budget.Plan.Grid

section

variable {β : ℝ}

open Finset StatisticalMechanics Scale Budget.Geometry
open NonGaussian.Encounter (cube)
open Trial.Relay (offset offset_subset)

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid β ν R N)
    {Z D J : Finset Site} {c : Site} {i : ℕ}

def U (g : Gap c R D) (J : Finset Site) := core g J t.w
def W (g : Gap c R D) (J : Finset Site) := region g J t.w

def length (i : ℕ) := trialRadius t.r N t.α (step t.J) (t.height i)
def outerRadius (i : ℕ) := wallRadius t.r N t.α (step t.J) (t.height i)
def mesh (i : ℕ) := period t.r N (t.height i + step t.J)

def parent (o : Site) (i : ℕ) :=
  NonGaussian.Encounter.cube (corner (t.mesh i) (cell (t.mesh i) o)) (t.mesh i)

theorem radii (hi : i < t.f) :
    t.r ≤ t.length i ∧ t.length i < t.outerRadius i ∧ t.outerRadius i ≤ t.w := by
  have h := t.resolution.level t.stop hi
  have hk : t.r ≤ Scale.radius t.r N (i * step t.J) :=
    (radius_zero t.r N).symm.trans_le (radius_mono t.r t.size.one h.start)
  refine ⟨hk.trans h.radii.1.le,h.radii.2.1,h.radii.2.2.le.trans ?_⟩
  apply Nat.floor_le_of_le
  simpa only [one_mul] using! t.size.fits
    (by linarith only [t.large] : 1 ≤ N^t.β) (t.layer_bound _ (t.layer_mem hi)).2

theorem mesh_bound (hi : i < t.f) : 0 < t.mesh i ∧ t.mesh i ≤ t.w := by
  have hl := t.layer_bound _ (t.layer_mem hi)
  refine ⟨period_pos t.size.positive _ _,(Nat.cast_le (α := ℝ)).mp ?_⟩
  refine (period_bounds t.r t.size.one (t.resolution.reserve.le.trans hl.1)).2.trans ?_
  simpa only [one_mul] using! t.size.fits (by linarith only [t.large] : 1 ≤ N^t.β) hl.2

theorem covers (hi : i < t.f) (ω : t.Ω Z) {b : ↥(t.B Z)}
    (hb : b ∈ kept t.r (t.V Z) ω) :
    move (location t.r ω b) (box (2 * t.outerRadius i)) ⊆
      t.parent (location t.r ω b) i := by
  intro y hy
  have hm := t.layer_mem hi
  have hx := (t.layer_bound _ hm).1
  refine (cell_iff (t.mesh_bound hi).1).mp
    (kept_clear t.size.positive t.size.one hx hm ω hb ?_)
  have he := Bridge.in_cube.mp hy
  rw [Nat.cast_mul,Nat.cast_two] at he
  exact he.trans (mul_le_mul_of_nonneg_left (Nat.floor_le (by
    have := t.size.base
    positivity)) zero_le_two)

variable (g : Gap c R D)

theorem covers_parent (hw : 1 / g.width ≤ N^t.β) (hi : i < t.f)
    (ω : t.Ω (t.U g J)) (b : ↥(t.B (t.U g J))) :
    t.parent (location t.r ω b) i ⊆ t.W g J := by
  intro y hy
  have he := cell_dist (t.mesh_bound hi).1 ((cell_iff (t.mesh_bound hi).1).mpr hy)
  exact Geometry.support t.size.positive t.size.side_pos
    (t.size.width g.width_pos hw) t.size.block_fits ω b
    (Bridge.in_cube.mpr (he.trans (Nat.cast_le.mpr (t.mesh_bound hi).2)))

theorem covers_all (hw : 1 / g.width ≤ N^t.β) (hi : i < t.f)
    (ω : t.Ω (t.U g J)) (b : ↥(t.B (t.U g J))) :
    Trial.Relay.offset (location t.r ω b) (t.length i) ⊆ t.W g J := by
  obtain ⟨_,hl,hu⟩ := t.radii hi
  intro y hy
  have he := Bridge.in_cube.mp (Trial.Relay.offset_subset _ _ hy)
  exact Geometry.support t.size.positive t.size.side_pos
    (t.size.width g.width_pos hw) t.size.block_fits ω b
    (Bridge.in_cube.mpr (he.trans (Nat.cast_le.mpr (hl.le.trans hu))))

end

section

variable {β : ℝ}

open Finset StatisticalMechanics Scale
open Trial.Magnetic (Tag)
open Trial.Relay (offset)
open Budget.Geometry (location)

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid β ν R N)

def tag (U : Finset Site) (ω : t.Ω U) (b : ↥(t.B U)) (i : ℕ) : Trial.Magnetic.Tag :=
  (Nat.pair (Fintype.equivFin ↥(t.B U) b).val i,Trial.Relay.offset (Geometry.location t.r ω b) (t.length i),
    trialWeight ν t.r N t.α (step t.J) (t.height i))

def record (U : Finset Site) (ω : t.Ω U) (z : t.Stops U) (S : Finset ↥(t.B U)) : Finset Trial.Magnetic.Tag :=
  (S.filter fun b => (z b).val < t.f).image fun b => t.tag U ω b (z b).val

def complete (U : Finset Site) (ω : t.Ω U) (z : t.Stops U) : Finset Trial.Magnetic.Tag :=
  t.record U ω z univ

variable {U : Finset Site} {ω ω' : t.Ω U} {z : t.Stops U}
  {a b : ↥(t.B U)} {i j : ℕ} {S : Finset ↥(t.B U)} {q : Trial.Magnetic.Tag}

theorem tag_index (h : t.tag U ω a i = t.tag U ω' b j) : a = b ∧ i = j := by
  have he := Nat.pair_eq_pair.mp (congrArg Prod.fst h)
  exact ⟨(Fintype.equivFin _).injective (Fin.ext he.1),he.2⟩

theorem mem_record : q ∈ t.record U ω z S ↔
    ∃ b ∈ S, (z b).val < t.f ∧ t.tag U ω b (z b).val = q := by
  simp only [record,mem_image,mem_filter,and_assoc]

theorem mem_complete : q ∈ t.complete U ω z ↔
    ∃ b, (z b).val < t.f ∧ t.tag U ω b (z b).val = q := by
  simp only [complete,t.mem_record,mem_univ,true_and]

theorem tag_fresh (hb : b ∉ S) : t.tag U ω b i ∉ t.record U ω' z S := by
  intro h
  obtain ⟨a,ha,_,he⟩ := t.mem_record.mp h
  exact hb ((t.tag_index he).1 ▸ ha)

end

section

variable {β : ℝ}

open Finset Scale NonGaussian
open Trial.Magnetic (Tag)
open Budget.Geometry (location)

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid β ν R N)

structure MagneticPrice (U V : Finset Site) (F : Finset Trial.Magnetic.Tag → ℝ) (E A : ℝ) where
  H : Finset Trial.Magnetic.Tag → Site → ℝ
  error : 0 ≤ E
  constant : 0 ≤ A
  cover : ∀ ω : t.Ω U, ∀ b : ↥(t.B U), ∀ i : ℕ, i < t.f → (t.tag U ω b i).2.1 ⊆ V
  nonneg : ∀ L, Inside V L → ∀ x ∈ V, 0 ≤ H L x
  budget : ∀ L, Inside V L → ∑ x ∈ V, H L x ≤ A * (boxSum ν R / precision t.α ν R t.r)
  single : ∀ L, Inside V L → ∀ ω : t.Ω U, ∀ b : ↥(t.B U), ∀ i : ℕ, i < t.f →
    t.tag U ω b i ∉ L → F (insert (t.tag U ω b i) L) ≤
      F L + E + (t.tag U ω b i).2.2^2 *
        ∑ x ∈ V, H L x * windowMass (Geometry.location t.r ω b) (t.length i) x

variable {U V : Finset Site} {b : ↥(t.B U)} {S : Finset ↥(t.B U)}

theorem record_redraw (hb : b ∉ S) (ω : t.Ω U) (z : t.Stops U) (q : ↥(Geometry.choices t.k b)) :
    t.record U (redraw b ω q) z S = t.record U ω z S := by
  unfold record
  exact image_congr fun i hi => by
    have h : i ≠ b := ne_of_mem_of_not_mem (mem_filter.mp hi).1 hb
    rw [tag,Geometry.location,redraw_other h]
    rfl

theorem record_update (hb : b ∉ S) (ω : t.Ω U) (z : t.Stops U) (j : t.StopIndex) :
    t.record U ω (Function.update z b j) S = t.record U ω z S := by
  ext q
  rw [mem_record,mem_record]
  exact exists_congr fun a => and_congr_right fun ha => by
    rw [Function.update_of_ne (ne_of_mem_of_not_mem ha hb)]

theorem record_insert (hb : b ∉ S) (ω : t.Ω U) (z : t.Stops U) (j : t.StopIndex) :
    t.record U ω (Function.update z b j) (insert b S) =
      if j.val < t.f then insert (t.tag U ω b j.val) (t.record U ω z S) else t.record U ω z S := by
  rw [record,filter_insert]
  split
  · rename_i hi
    rw [Function.update_self] at hi
    rw [image_insert,Function.update_self,ite_eq_left hi]
    exact congrArg (insert (t.tag U ω b j.val)) (t.record_update hb ω z j)
  · rename_i hi
    rw [Function.update_self] at hi
    rw [ite_eq_right hi]
    exact t.record_update hb ω z j

variable {t} {F : Finset Trial.Magnetic.Tag → ℝ} {E A : ℝ}

theorem MagneticPrice.record_inside (p : t.MagneticPrice U V F E A)
    (ω : t.Ω U) (z : t.Stops U) (S : Finset ↥(t.B U)) : Inside V (t.record U ω z S) := by
  intro q hq
  obtain ⟨b,_,hi,rfl⟩ := t.mem_record.mp hq
  exact p.cover ω b _ hi

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid
end
