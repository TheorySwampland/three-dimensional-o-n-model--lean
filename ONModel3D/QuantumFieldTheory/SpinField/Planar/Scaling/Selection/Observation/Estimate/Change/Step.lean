module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Sensor

/-! # Joint transfer of one adjacent increment at the original lattice -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change

open Critical NonGaussian MeasureTheory Filter Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Grid (Law)
open Displacement
open Displacement renaming central → derivative
open Shell (mirror)
open Stress.Fixed.Construction.Mesh.Grid
open Stress.Fixed.Construction.Mesh renaming sample → measured

/-- Local consequences of mirror detection and the two parity gains
at a support radius w. -/
structure Comparison (ν : Law) (J K e F : ℝ) (b w : ℕ) : Prop where
  wall : Wall ν J
  gain : ∀ W D, RootMoments ν w W D → MomentDecay ν w W b e (K * D)
  transfer : TransferAt ν F (reach b w)

def constant (F C J K H e G : ℝ) (b : ℕ) : ℝ :=
  18 * pairCost F (ratio C b) G (shiftPrice J G (mirrorCost J K H e))

variable {ν : Law} {g : ℕ → ℝ} {A C γ c H q p J K e ε F T : ℝ} {b k n m L : ℕ}

theorem step (hν : IsFreeBoundaryState betaChi ν) (W : Window) (Y : Marks)
    (hk : 4 ≤ (k:ℝ)) (ha : Adjacent g n m)
    (hA : 0 ≤ A) (hC : 102 ≤ C) (hq : 24 ≤ q) (hp : p ≤ q)
    (hℓ : 8 ≤ length g m) (hε : 0 < ε) (he : ε ≤ e) (hε' : ε ≤ 1)
    (hJ : 0 < J) (hK : 0 < K) (hH : 0 < H) (hF : 0 < F)
    (hcmp : Comparison ν J K e F b (support g C A m))
    (hroot : PairRoot ν (Net.reading W ν Y k) g A C γ c H p n m)
    (hcut : Real.exp (-(c * depth A (g m)^γ)) ≤ g m ^ 4)
    (hpow : g m ^ ε * depth A (g m) ^ (q+16) ≤ g m^(ε/2))
    (hL : 2 * reach b (support g C A m) ≤ L) (hT : 1 ≤ T)
    (h₁ : (L:ℝ) ≤ T*m) (h₂ : (m:ℝ) ≤ T*L) :
    let U := Net.reading W ν Y k
    total (reading U g A m - reading U g A n) L ≤
      constant F C J K H e (gridCost W k) b * T^27 * g m ^ (ε/2) := by
  let U := Net.reading W ν Y k
  let w := support g C A m
  let G := gridCost W k
  let D := ratio C b
  let R := shiftPrice J G (mirrorCost J K H e)
  let E := pairCost F D G R * T^27 * g m ^ (ε/2)
  have hm := ha.positive.trans_le ha.le
  have hm' : 0 < (m:ℝ) := by positivity
  have ht := ha.fine
  have hu := ha.decrease.trans ha.coarse
  have hM := depth_one hA ht hu
  have hn := depth_one hA (ht.trans_le ha.decrease) ha.coarse
  have hG : 0 < G := gridCost_pos _ hk
  have hR : 0 < R := by
    have hd := shiftCost_pos cost_pos e
    have hrate := Displacement.rate_pos
    unfold R shiftPrice mirrorCost
    positivity
  have hw : length g m ≤ (w:ℝ) := support_le hC hM hℓ
  have hw' : 0 < w := Nat.cast_pos.mp ((by positivity : 0 < length g m).trans_le hw)
  obtain ⟨hr,hr'⟩ := reach_lower b w
  have hs : 2*w < reach b w := by omega
  have hI : 0 ≤ intensity m (g m) (depth A (g m)) q := by
    have hM' := zero_lt_one.trans_le hM
    unfold intensity
    positivity
  have hprobe (a : Part) :
      (L:ℝ)^3 * prediction (scalar a (reading U g A m - reading U g A n)) L ≤ E ∧
      (L:ℝ)^4 * prediction (derivative 0 (scalar a (reading U g A m - reading U g A n))) L ≤ E := by
    obtain ⟨Z,V,hz,hv⟩ := hroot a
    have hx := sensor hν W Y hk (same hm ht hu) hA hC hq hℓ a
    have hy := sensor hν W Y hk ha hA hC hq hℓ a
    rw [scalar_sub,reading,reading,scalar_smooth,scalar_smooth]
    refine both (X := increment (probe U g A a m) (probe U g A a n)
      (radius g m) (radius g n)) hν hm' ht hu hM (ratio_one hC b) hT hε hε'
      hG.le hR.le hF.le hw hs (reach_le hC hM hℓ b) hL h₁ h₂ hpow hcmp.transfer
      ((hx.inBox hν).sub (hy.inBox hν)) (hx.initial_mean hy hs) (hx.initial hy hs) ?_
    intro s hss
    refine hx.mirror_le hy hν hJ hcmp.wall hm' ht hu hG.le hI hw
      (by change 20*w ≤ s/2; omega) (le_add_of_nonneg_right (by positivity)) ?_
    exact raw_mirror hν hJ hcmp.wall hK hH hε he hp (by linarith only [hq])
      hm' ht hM hw' hr hr' hss hcut hz (hcmp.gain V _ hv)
  have hx := reading_data hν W Y hk (by linarith only [hℓ] : 4 ≤ length g m) hM
  have hy := reading_data hν W Y hk (by linarith only [ha.length_right,hℓ] : 4 ≤ length g n) hn
  refine ((hx.sub hy).total_le (fun a => (hprobe a).1) (fun a => (hprobe a).2)).trans_eq ?_
  unfold E constant
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change
end
