module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Grid.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The grids of a contracted cluster and its fixed exterior have
a common depth with two fixed offsets. Integer-power dilation
commutes exactly with rounding at the corresponding finer depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short

open Selection.Return.Local
open Smooth (Region Mesh sites separated positions)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Filter
open scoped Topology

variable {p q m : ℕ}
local notation "b" => (width m:ℝ)

abbrev Cloud (q : ℕ) := Fin q → Fin 3 → ℝ

def region (x : Cloud q) : Region q := fun i => x i.1 i.2

def origin (y : Cloud p) : Cloud (p+1) := Fin.cons 0 y

def smaller (m k : ℕ) (x : Cloud q) : Cloud q := ((width m:ℝ)⁻¹)^k • x

theorem smaller_inj (k : ℕ) {x : Cloud q} (hx : Function.Injective x) :
    Function.Injective (smaller m k x) := by
  have hb : 0 < b := Nat.cast_pos.mpr (width_pos _)
  intro i j he
  exact hx ((smul_right_injective (Fin 3 → ℝ) (show (b⁻¹)^k ≠ 0 by positivity)) he)

theorem apart (hb : 1 < b) {x : Cloud q} {y : Cloud p}
    (hx : Function.Injective x) (hy : Function.Injective (origin y)) :
    ∀ᶠ k in atTop, Function.Injective (Fin.append (smaller m k x) y) := by
  obtain ⟨h₀,h₁⟩ := Fin.cons_injective_iff.mp hy
  have hb₀ := one_pos.trans hb
  have hsep : ∀ᶠ k in atTop, ∀ i j, smaller m k x i ≠ y j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have hz := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (inv_nonneg.mpr hb₀.le) (inv_lt_one_of_one_lt₀ hb)).smul_const (x i)
    rw [zero_smul] at hz
    exact hz.eventually (isOpen_ne.mem_nhds (show (0 : Fin 3 → ℝ) ≠ y j from
      fun e => h₀ ⟨j,e.symm⟩))
  exact hsep.mono fun k hk => Fin.append_injective_iff.mpr ⟨smaller_inj k hx,h₁,hk⟩

def snap (m n : ℕ) (x : Cloud q) := Smooth.Grid.snap (width m) n (region x)

theorem snap_append (n : ℕ) (x : Cloud q) (y : Cloud p) :
    sites (snap m n (Fin.append x y)) =
      Fin.append (sites (snap m n x)) (sites (snap m n y)) := by
  funext i
  cases i using Fin.addCases
  · funext j
    simp only [sites,snap,region,Smooth.Grid.snap,Fin.append_left]
  · funext j
    simp only [sites,snap,region,Smooth.Grid.snap,Fin.append_right]

theorem snap_origin (n : ℕ) (y : Cloud p) :
    sites (snap m n (origin y)) = Fin.cons 0 (sites (snap m n y)) := by
  funext i
  refine Fin.cases ?_ (fun _ => rfl) i
  funext j
  simp [sites,snap,region,Smooth.Grid.snap,origin]

theorem snap_smaller {k n : ℕ} (h : k ≤ n) (x : Cloud q) :
    snap m n (smaller m k x) = snap m (n-k) x := by
  have hb : 0 < b := Nat.cast_pos.mpr (width_pos _)
  funext i
  simp only [snap,region,Smooth.Grid.snap,smaller,Pi.smul_apply,smul_eq_mul,
    ← mul_assoc,inv_pow,← pow_sub₀ b hb.ne' h]

def Ready (m : ℕ) (K : ℝ) (n : ℕ) (w : Mesh q) : Prop :=
  (∀ i, ‖sites w i‖ ≤ K*(width m:ℝ)^n) ∧
    ∀ i j, i ≠ j → (width m:ℝ)^n ≤ ‖sites w i-sites w j‖

theorem Ready.mono {K K' : ℝ} {n : ℕ} {w : Mesh q} (h : Ready m K n w)
    (hK : K ≤ K') : Ready m K' n w :=
  ⟨fun i => (h.1 i).trans (mul_le_mul_of_nonneg_right hK (by positivity)),h.2⟩

theorem depth (hb : 1 < b) {x : Cloud q} (hx : Function.Injective x) :
    ∃ d : ℕ, ∃ K : ℝ, ∀ᶠ n in atTop, Ready m K (n-d) (snap m n x) := by
  have hz : region x ∈ separated q := hx
  obtain ⟨K,hK,hm,hs⟩ := exists_compact_between (isCompact_singleton (x := region x))
    Smooth.open_separated (Set.singleton_subset_iff.mpr hz)
  obtain ⟨d,C,hc⟩ := Smooth.depth hb hK hs
  have hi : region x ∈ interior K := hm (Set.mem_singleton _)
  have hw : 1 < width m := by exact_mod_cast hb
  refine ⟨d,C,?_⟩
  filter_upwards [eventually_ge_atTop d,(Smooth.Grid.point_snap_tendsto hw (region x)).eventually
    (mem_interior_iff_mem_nhds.mp hi)] with n hn hg
  exact hc n hn _ hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short
end
