module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Heat.Offset
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Heat.Slab
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Point

/-! A positive insertion below the cut can be multiplied by any
bounded Borel reading on a separated lower slab. The resulting
lattice forecast is still strongly realized in the physical frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Heat

open Filter MeasureTheory StatisticalMechanics
open Selection.Threshold (Fiber)
open Detection.Positive.Cross (Frame Space)
open Detection.Positive.Transfer (plane)
open Detection.Mixing (borel borel_zero borel_norm)
open Wall (vacuum)
open Wall.Separation.Patch (Reading predictOld)
open Wall.Separation.Patch.Density (behind behind_ae behind_local behind_bounded)
open Stress.Fixed (IsBoundedObservable prediction)
open Stress.Fixed.Gap.Report renaming Test → TestBound
open scoped Topology InnerProductSpace

variable {ι : Type*} {P : Fiber} {l : Filter ι} {U : Ultrafilter ι}
    {n m p q r : ℕ} {N : ι → ℕ} {C : Frame P l} {X W : Reading}
    {Y Z : ι → Reading} {a b c δ : ℝ}

open Wall.Separation.Patch.Density (Paid)
open Delete.Exterior (radius_limit time_order)
open Thermal.Dose.Transport.Physical.Sample (Strong)
open scoped Classical

structure Source (l : Filter ι) (N : ι → ℕ) (Y : ι → Reading) : Prop where
  positive : ∀ᶠ i in l, ∀ σ, 0 ≤ Y i σ
  price : ∀ s > (0:ℝ), s ≤ 1 → Paid l (fun i => ⌊s*N i⌋₊) Y

def Panel (l : Filter ι) (N : ι → ℕ) (a b : ℝ) (Z : ι → Reading) : Prop :=
  ∀ᶠ i in l, TestBound (Z i) 1 ∧
    DependsOn (Z i) (Stiffness.Markov.lower 2 (- (⌊a*N i⌋₊ : ℤ))) ∧
    DependsOn (Z i) (box ⌊b*N i⌋₊ : Set Site)

private theorem count_add {f g : ι → ℕ} (k : ℕ)
    (hf : Tendsto (fun i => (f i:ℝ)/N i) l (𝓝 a))
    (hg : Tendsto (fun i => (g i:ℝ)/N i) l (𝓝 b)) :
    Tendsto (fun i => (↑(f i+k*g i : ℕ):ℝ)/N i) l (𝓝 (a+k*b)) := by
  simpa only [Nat.cast_add,Nat.cast_mul,add_div,mul_div_assoc] using hf.add (hg.const_mul (k:ℝ))

private theorem counts (hn : Tendsto N l atTop) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hδ : 0 < δ) (hg : 2*a ≤ δ) (hm : 32*c ≤ δ) :
    ∀ᶠ i in l,
      let p := ⌊c*N i⌋₊
      let q := ⌊a*N i⌋₊
      let m := ⌊δ*N i⌋₊
      let r := ⌊(3*δ+b)*N i⌋₊
      2 ≤ p ∧ 8*p < m-q ∧ m+4*p < r ∧ q+⌊b*N i⌋₊ < r := by
  have h₁ := radius_limit hn hc
  have h₂ := radius_limit hn ha
  have h₃ := radius_limit hn hδ
  have h₄ := radius_limit hn (show 0 < 3*δ+b by positivity)
  have h₅ := count_add 1 h₂ (radius_limit hn hb)
  rw [Nat.cast_one,one_mul] at h₅
  filter_upwards [((tendsto_nat_floor_mul_atTop _ hc).comp hn).eventually_ge_atTop 2,
    (time_order hn (count_add 8 h₂ h₁) h₃ (by norm_num; linarith)).1,
    (time_order hn (count_add 4 h₃ h₁) h₄ (by norm_num; linarith)).1,
    (time_order hn h₅ h₄ (by linarith)).1] with i hi hj hk hl
  dsimp only [Function.comp_apply] at *
  omega

variable [CompleteSpace P.E] {F : Frame P (U : Filter ι)}

theorem Regular.point (h : Regular F N) (ha : 0 < a) (hb : 0 < b)
    (hδ : 0 < δ) (hg : 2*a ≤ δ)
    (hy : Source U N Y) (hz : Panel U N a b Z) :
    ∃ y, Strong F (fun i => borel 0 (fun σ => behind ⌊δ*N i⌋₊ (Y i) σ * Z i σ)) y := by
  let c := min (δ/32) 1
  have hc : 0 < c := by unfold c; positivity
  have hm : 32*c ≤ δ := by linarith only [show c ≤ δ/32 from min_le_left _ _]
  obtain ⟨B,hB,hr⟩ := hy.price c hc (min_le_right _ _)
  obtain ⟨D,hD,hd⟩ := shift_price
  obtain ⟨E,hE,he⟩ := slot_norm
  let S := fun i => slot ⌊δ*N i⌋₊ ⌊a*N i⌋₊ (Y i) (Z i)
  have ht := counts h.grows ha hb hc hδ hg hm
  have h₁ : ∀ᶠ i in U, ‖borel 0 (S i)‖ ≤ E*B := by
    filter_upwards [ht,hy.positive,hr,hz] with i hi hi' hh hw
    exact (he (lt_of_lt_of_le (by decide : 0 < 2) hi.1) hi.2.1 hh.1 hh.2.1 hi' hw.1).trans
      (mul_le_mul_of_nonneg_left hh.2.2 hE.le)
  have h₂ : ∀ᶠ i in U, IsBoundedObservable (S i) ∧
      DependsOn (S i) (Stiffness.Markov.lower 2 0) ∧
      DependsOn (S i) (box (⌊(3*δ+b)*N i⌋₊-1) : Set Site) ∧
      prediction (S i) ⌊(3*δ+b)*N i⌋₊ ≤ D*B := by
    filter_upwards [ht,hy.positive,hr,hz] with i hi hi' hh hw
    obtain ⟨hi,hj,hk,hl⟩ := hi
    refine ⟨slot_bounded hh.1 hw.1 _ _,slot_lower hh.2.1 (by omega) hw.2.1,
      slot_inside hh.2.1 (by omega) hw.2.2 hl,?_⟩
    let q := ⌊a*N i⌋₊
    have hu : TestBound (Z i ∘ shift (Pi.single 2 (q:ℤ))) 1 :=
      ⟨hw.1.1.comp (continuous_shift _).measurable,fun _ => hw.1.2 _⟩
    refine (price_mul (by omega) (behind_bounded hh.1 (⌊δ*N i⌋₊-q)) (fun _ => hi' _) hu).trans ?_
    exact (hd hi (by unfold q; omega) hh.1 hh.2.1).trans (mul_le_mul_of_nonneg_left hh.2.2 hD.le)
  obtain ⟨y,hy⟩ := h.slab ha (radius_limit h.grows ha) (by positivity) h₁
    (by positivity) (by positivity) h₂
  refine ⟨y,Tendsto.congr' ?_ hy⟩
  filter_upwards [ht,hr,hz] with i hi hh hw
  have hv := hi.2.1
  unfold S
  rw [slot_pair hh.1 hw.1 (by omega)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Heat
end
