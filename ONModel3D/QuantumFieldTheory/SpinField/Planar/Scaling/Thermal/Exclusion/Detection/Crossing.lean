module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Placement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Trim.Both

/-! The four active labels in the actual two-source bond law. All
parameters for a finite inspection are fixed before taking the
preparation and source limits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Delete.Bond (Sample labels edge label_eq connected_mono signed record)
open Colour (Leg)
open Wall (Geometry active scale)
open XY.Current (internalBonds mem_internal)
open NonGaussian.Charge.Tail (radius)
open NonGaussian.NearLeg (cast_radius)

open NonGaussian (betaChi)
open Wall (vacuum four)
open Delete (observe)
open scoped Topology

variable {ι : Type*} {l : Filter ι} {B K R G : ℕ} {N : ι → ℕ} {P : ι → Wall.Pair}
    {v : Belt Sample B K} {e : Bool} {M d U b : ℝ}

def Prepared (p : Wall.Pair) (B K n R G : ℕ) (e : Bool) (M d : ℝ) : Prop :=
  ∀ side, ∀ j < 24,
    let r := rings R G B K n e side
    Trim.Support p (r.t j) (r.L j) ∧ Trim.cost p (r.t j) (r.L j) ≤ M * ((R : ℝ)^d)

def Balanced (p : Wall.Pair) (B K n R G : ℕ) (e : Bool) : Prop :=
  ∀ side, ∀ j < 24, (rings R G B K n e side).Exchange (source p) j

def Mixed (p : Wall.Pair) (B K n R G : ℕ) (e : Bool) : Prop :=
  ∀ side, ∀ j < 24, ∀ i, (rings R G B K n e side).Mix (source p) (1/1024) j i

private theorem small_miss (hs : v.spin = Prod.fst)
    (hv : ∀ n, v.law n betaChi = Delete.law K (Ring.radius B K n) betaChi)
    (hg : ∀ᶠ i in l, Geometry (P i) B K (N i))
    (hc : ∀ᶠ i in l, SingleCut v (P i) (N i) b d U)
    (hx : Tendsto (fun i => ∫ σ, (P i).X σ ∂vacuum) l (𝓝 0)) :
    ∀ᶠ i in l, ∀ j, (source (P i)).real (Delete.miss B K (N i) j) ≤ 1/1024 := by
  have h := hx.const_mul (U * Wall.nearScale B K d / weight B K d)
  rw [mul_zero] at h
  filter_upwards [hg, hc, h.eventually_le_const (by norm_num : (0 : ℝ) < 1/1024)]
    with i h₁ h₂ h₃ j
  exact (miss_bound hs (hv _) h₁ h₂ j).trans h₃

theorem four_bound (ht : Current.BoundedTwist) (hd : d ≤ 3) (hM : 0 ≤ M) :
    ∃ R₀ : ℕ, 64*64 ≤ R₀ ∧
      ∀ {R G B K : ℕ} {v : Belt Sample B K} {N : ι → ℕ} {P : ι → Wall.Pair}
        {U b : ℝ} {e : Bool},
      R₀ ≤ R → 1 ≤ G → 4 * width R G 24 ≤ B →
      v.spin = Prod.fst →
      (∀ n, v.law n betaChi = Delete.law K (Ring.radius B K n) betaChi) →
      Tendsto N l atTop → (∀ᶠ i in l, Geometry (P i) B K (N i)) →
      (∀ᶠ i in l, SingleCut v (P i) (N i) b d U) →
      Tendsto (fun i => ∫ σ, (P i).X σ ∂vacuum) l (𝓝 0) →
      Tendsto (fun i => ∫ σ, (P i).source σ ∂vacuum) l (𝓝 1) →
      (∀ᶠ i in l, Prepared (P i) B K (N i) R G e M d) →
      (∀ᶠ i in l, Balanced (P i) B K (N i) R G e) →
      (∀ᶠ i in l, Mixed (P i) B K (N i) R G e) →
      ∀ᶠ i in l, (source (P i)).real
        (four Prod.fst ((observe (P i) B K (N i)).record e))ᶜ ≤ 1/16 := by
  obtain ⟨R₀,T,hR₀,hT,hboth⟩ := Trim.both ht hd hM (by norm_num : (0 : ℝ) < 1/4)
  refine ⟨R₀, hR₀, ?_⟩
  intro R G B K v N P U b e hR hG hB hs hv hn hg hc hx hm hp he hi
  have hbig := hn.eventually (large_rings v.collar v.size e
    (by omega : 1 ≤ R) hG T)
  filter_upwards [hg, small_miss hs hv hg hc hx, hbig, hp, he, hi,
    hm.eventually_le_const (by norm_num : (1 : ℝ) < 9/8)]
    with i hgeo hmiss hlarge hprep hex hmix hmass
  let r := rings R G B K (N i) e
  have hfit : Fits B K (N i) e r 24 := fits hgeo (hR₀.trans hR) hG hB hlarge.1
  have hjoint : ∀ side, ∀ j < 24, (r side).Both (source (P i)) j := by
    intro side j hj
    have ht := hlarge.2 side j
    have heq : (r side).L j = R * (r side).t j := rfl
    have h₁ : R₀ * (r side).t j ≤ (r side).L j := Nat.mul_le_mul_right _ hR
    refine hboth ht h₁ ?_
    have ht' : (0 : ℝ) < (r side).t j := Nat.cast_pos.mpr (hT.trans ht)
    rw [show ((r side).L j : ℝ) / (r side).t j = R by
      rw [heq, Nat.cast_mul, mul_div_cancel_right₀ _ ht'.ne']]
    exact hprep side j hj
  rw [← total] at hmass
  exact (control hgeo hfit (coherent _) hmass (by norm_num : (0 : ℝ) ≤ 1/1024)
    hmiss hjoint hex hmix).trans (by norm_num)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection
end
