module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Buffer.Forecast
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Separate.Planar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Volume.Cube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Layer.Price
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Area
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A fixed physical gap bounds the entropy price of a buffered
hole independently of its temperature and digit depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Buffer

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Equator.Plane.Bridge (Config)
open Length (Band)
open Finset UniqueCFT.Entropy
open Equator.Loop.Time
open Equator.Plane (block data layer place)
open Equator.Prior (flat)
open Equator.Prior.Square (shannon)
open Equator.Plane.Limit (eventually_layer)
open Recovery.Plane.Hole.Layer (cut holes Region room separated eventually_fits cut_Y cut_Z)
open Recovery.Plane.Hole.Area (planar_norm)
open scoped Topology

theorem digits_limit (β : Band) {n : ℕ} {Y Z : Finset Sweep.Site}
    (hy : Y ⊆ layer n) (hz : Z ⊆ layer n) (hYZ : Disjoint Y Z) :
    Tendsto (fun k => UniqueCFT.Entropy.cmi (shannon (data (sample β n)))
      (block k Y) (block k Z) (block k (layer n) \ (block k Y ∪ block k Z))) atTop
      (𝓝 (Equator.Prior.cmi (sample β n) (flat Z) (flat Y) (flat (layer n \ (Y ∪ Z))))) := by
  let B := layer n \ (Y ∪ Z)
  have hb : B ⊆ layer n := sdiff_subset
  have hd : Disjoint (Z ∪ Y) B := by
    rw [Finset.union_comm Z Y]
    exact disjoint_sdiff_self_right
  have hall : Z ∪ Y ∪ B ⊆ layer n := union_subset (union_subset hz hy) hb
  have hl := Equator.Prior.Square.information_limit (ν := sample β n) hYZ.symm hd
    fun A ha => Equator.Prior.Square.fits_fine (Surface.Volume.cube_fits β (Equator.Prior.Square.flat_box (ha.trans hall)))
  refine hl.congr fun k => ?_
  simp only [B, Equator.Plane.block_union, Equator.Plane.block_sdiff, UniqueCFT.Entropy.cmi]
  rw [union_comm (block k Z) (block k Y)]
  ring

theorem bounded (β : ℕ → Band) (hb : Surface.Sheet.Block) (U : Filter ℕ) (Y Z : Light.Patch) (r : ℕ → ℝ)
    {K s : ℝ} (hs : 0 < s) (hr : Tendsto r U atTop)
    (hgeom : ∀ᶠ i in U, ∀ᶠ n : ℕ in atTop,
      Y i n ⊆ layer n ∧ Z i n ⊆ layer n ∧ Disjoint (Y i n) (Z i n) ∧
      (∀ y ∈ Y i n, ‖place y‖ ≤ K * r i) ∧
      (∀ y ∈ Y i n, ∀ x ∈ layer n \ (Y i n ∪ Z i n), s * r i ≤ ‖place y - place x‖)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ p in Light.mesh U,
      UniqueCFT.Entropy.cmi (shannon (data (sample (β p.1) p.2.1))) (Y.bits p) (Z.bits p)
        (Light.Patch.total p \ (Y.bits p ∪ Z.bits p)) ≤ C := by
  obtain ⟨c,hc,hBlock⟩ := Surface.Square.blocked hb
  let k : ℕ := ⌈32*K/s⌉₊
  let l (i : ℕ) : ℝ := s * r i / 32
  let C₀ : ℝ := ((Equator.Rim.Separate.columns k).card : ℝ) * c
  have hC₀ : 0 ≤ C₀ := mul_nonneg (Nat.cast_nonneg _) hc
  refine ⟨C₀ + 1, add_nonneg hC₀ zero_le_one, ?_⟩
  rw [Light.eventually_mesh]
  filter_upwards [hr.eventually_ge_atTop (32/s), hgeom] with i hri hi
  have hℓ : 1 ≤ l i := by
    have h := (div_le_iff₀ hs).mp hri
    unfold l
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 32), one_mul, mul_comm]
    exact h
  have hrad : K * r i ≤ (k:ℝ) * l i := by
    calc
      _ = (32*K/s) * l i := by
        unfold l
        field_simp [hs.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (zero_le_one.trans hℓ)
  have hPad : ∀ᶠ n : ℕ in atTop, K * r i + 16*l i ≤ (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [hi, hPad] with n hn hpad
  obtain ⟨hy,hz,hYZ,hnear,hfar⟩ := hn
  let B := layer n \ (Y i n ∪ Z i n)
  have hb : B ⊆ layer n := sdiff_subset
  have hbZ : Disjoint B (Z i n) :=
    disjoint_left.mpr fun x hx hxZ => (mem_sdiff.mp hx).2 (mem_union_right _ hxZ)
  have hRoom : Equator.Rim.Separate.Room n k (l i) 0 (flat (Y i n)) := by
    intro x hx
    obtain ⟨y,hy',rfl⟩ := mem_image.mp hx
    constructor
    · linarith only [hnear y hy', hpad]
    · rw [sub_zero]
      exact (hnear y hy').trans hrad
  have hSep (x : Sweep.Site) (hx : x ∈ B) (y : Sweep.Site) (hy' : y ∈ Y i n) :
      32*l i ≤ |(x 0 : ℝ) - y 0| + |(x 1 : ℝ) - y 1| := by
    calc
      _ = s * r i := by unfold l; ring
      _ ≤ ‖place y - place x‖ := hfar y hy' x hx
      _ ≤ _ := planar_norm y x
  have hbound : Equator.Prior.cmi (sample (β i) n) (flat (Z i n)) (flat (Y i n)) (flat B) ≤ C₀ :=
    Surface.Separate.planar (a := 0) rfl (hBlock (β i) n) hc hℓ hz hy hb hYZ hbZ hRoom hSep
  have hlim := digits_limit (β i) hy hz hYZ
  exact hlim.eventually_le_const (hbound.trans_lt (lt_add_of_pos_right _ zero_lt_one))

theorem price_bounded (β : ℕ → Band) (hb : Surface.Sheet.Block)
    {ι : Type} [Fintype ι] (Y Z : ι → Region) {l : Filter ℕ} {r : ℕ → ℝ} {K s : ℝ}
    (hs : 0 < s) (hr : Tendsto r l atTop) (hd : ∀ᶠ i in l, separated Y Z i)
    (hg : ∀ᶠ i in l, room Y Z r K s i) :
    ∃ C : ℝ, ∀ᶠ p in Light.mesh l, (cut Y Z p).price (row β p) univ ≤ C := by
  have h₁ (j : ι) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ p in Light.mesh l,
      cmi (shannon (row β p)) (block p.2.2 (Y j p.1)) (block p.2.2 (Z j p.1))
        (Light.Patch.total p \ (block p.2.2 (Y j p.1) ∪ block p.2.2 (Z j p.1))) ≤ C := by
    refine bounded β hb l (fun i _ => Y j i) (fun i _ => Z j i) r (K := K) hs hr ?_
    filter_upwards [hd,hg] with i hi hgi
    filter_upwards [eventually_layer (Y j i),eventually_layer (Z j i)] with n hy hz
    exact ⟨hy,hz,hi.1 j,(hgi j).1,
      fun y h x hx => (hgi j).2 y h x (mem_sdiff.mp hx).2⟩
  choose C _ hC using h₁
  refine ⟨∑ j, C j, ?_⟩
  filter_upwards [eventually_all.mpr hC,eventually_fits Y Z hd] with p hcp hf
  refine sum_le_sum fun j _ => ?_
  rw [cut_Y hf,cut_Z hf]
  exact hcp j

theorem priced (β : ℕ → Band) (hb : Surface.Sheet.Block)
    {ι : Type} [Fintype ι] [DecidableEq ι] (Y Z : ι → Region)
    {U : Ultrafilter ℕ} {V : Ultrafilter Light.Index} (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    {r : ℕ → ℝ} {K s : ℝ} (hs : 0 < s) (hr : Tendsto r (U : Filter ℕ) atTop)
    (hd : ∀ᶠ i in U, separated Y Z i) (hg : ∀ᶠ i in U, room Y Z r K s i) :
    Priced β Y Z V := by
  obtain ⟨C,hC⟩ := price_bounded β hb Y Z hs hr hd hg
  exact ⟨C, hC.filter_mono hv⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Buffer
end
