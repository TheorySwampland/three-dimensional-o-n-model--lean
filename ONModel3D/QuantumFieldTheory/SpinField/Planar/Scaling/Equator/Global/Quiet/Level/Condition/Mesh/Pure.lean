module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Mesh.Weak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Mesh.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Moment.Excess
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Cut.Upper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! Rapid decay for two angle sets and, if these are all the
unmeasured sites, for the entropy of one end of the pure state.
The full remaining layer may reach the edges of the volume. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Mesh

open Critical Critical.Interaction Filter MeasureTheory Finset StatisticalMechanics
open NonGaussian (betaChi)
open Thermal.Reheat (distance)
open Equator.Prior.Volume (mem_layer flat_time ends_disjoint)
open Equator.Prior (flat)
open Equator.Plane (place layer)
open Equator.Window.Bridge (in_cube)
open Turn (ensemble Weak)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {Δ τ κ α A : ℝ} {a : ℕ → Spacing}

private theorem flat_box {n : ℕ} {Z : Finset UniqueCFT.Entropy.Sweep.Site}
    (hz : Z ⊆ layer n) : flat Z ⊆ box n := fun _ hx =>
  (mem_layer.mp (image_subset_image hz hx)).1

private theorem near {a : Spacing} {x y : Site} {t : ℝ}
    (hx : a.val * ‖x‖ ≤ κ) (hy : a.val * dist y x ≤ t) : a.val * ‖y‖ ≤ κ+t := by
  have h := norm_sub_norm_le y x
  rw [← dist_eq_norm] at h
  linarith only [mul_le_mul_of_nonneg_left h a.property.le,hx,hy]

theorem pure (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (ha : Vanishing a) (hl : Tendsto (fun j => law ν S (probeUnit ν S p) (a j)) atTop (𝓝 Q))
    (hs : Scales Q Δ) (hc : Conformal (Magnetic.kernel Q) Δ) (c : Spacing)
    (hτ : τ < 1) (hκ : 0 < κ) (hα : 0 < α) (hA : 0 ≤ A) (k : ℕ) :
    let z := Collision.adjust c (probeUnit ν S p)
    ∀ᶠ M : ℝ in atTop, ∀ b : ℝ, M^(-τ) ≤ b → b ≤ 1 →
      ∀ᶠ j in atTop, ∀ᶠ n in atTop, ∀ u : Amplitude.Mirror n, ∀ r : ℝ, r ≤ κ →
      0 ≤ u.field →
      (∀ i : ↥(box n), (a j).val * ‖i.val‖ ≤ r+2*b → u.field i ≤ A*M^(3-Δ)*dose z (a j)) →
      (∀ i : ↥(box n), (a j).val * ‖i.val‖ ≤ r+b → α*M^(3-Δ)*dose z (a j) ≤ u.field i) →
      ∀ Z X Y : Finset UniqueCFT.Entropy.Sweep.Site,
      Z ⊆ layer n → X ⊆ layer n \ Z → Y ⊆ layer n \ Z →
      (∀ i ∈ X, (a j).val * ‖place i‖ ≤ r) →
      (∀ i ∈ X, ∀ q ∈ Y, b ≤ (a j).val * dist (place i) (place q)) →
      Equator.Prior.cmi (ensemble u.law) (flat Z) (flat X) (flat Y) ≤ 1/(M*b)^k ∧
      (Z ∪ X ∪ Y = layer n → Quantum.record u.field Z X ≤ 1/(M*b)^k) := by
  intro z
  obtain ⟨s,B,hs',hB,hcharge⟩ := Moment.charge hν
    (show 0 ≤ 40000*(|(1:ℝ)|+1)*(3:ℕ) by positivity)
  obtain ⟨C,hC,hsmall⟩ := Amplitude.small hs'
  obtain ⟨D,hD,hw⟩ := weak hν hS hp ha hl hs c hτ (show 0 < κ+1 by positivity) hA
  have he : 0 < 1-1/s := sub_pos.mpr ((div_lt_one (by positivity)).mpr hs')
  obtain ⟨l,habs⟩ := absorb hτ hC (show 0 ≤ B*D^2 by positivity) he k
  filter_upwards [habs,hw,remote hν hS hp ha hl hs hc c hτ hκ hα hA l] with M hM hR hcl b hb hb'
  obtain ⟨hm,hb₀,h₁,h₂⟩ := hM b hb
  filter_upwards [hR _ hb,hcl _ hb hb'] with j hj hvol
  obtain ⟨R,hr,hr',hR',hgap,henergy⟩ := hj
  let N := distance (a j) (κ+1)
  let V := move 0 (box N)
  let d := b/(a j).val
  let m := A*M^(3-Δ)*dose z (a j)
  have haj : 0 < (a j).val := (a j).property
  have hdr : 80*(R:ℝ) < d := (lt_div_iff₀' haj).mpr hgap
  have hd : 8 ≤ d := by linarith only [hdr,show (2:ℝ) ≤ R by exact_mod_cast hr]
  have hbox : Tendsto box atTop atTop := tendsto_atTop.mpr eventually_subset_box
  filter_upwards [hbox.eventually hvol,eventually_subset_box (V.biUnion fun x => move x (box (40*R)))]
    with n hΛ hv
  intro u r hrκ hf hu hlow Z X Y hz hx hy hn hg
  have hclass := hΛ (X := X) (Y := flat Y) hf (flat_box hz) (fun _ h => flat_time h)
    (flat_box (hx.trans sdiff_subset)) (fun i h => (hn i h).trans hrκ)
    (fun i h i' ht => hu _ (near (hn i h) ht)) (fun i h i' ht => hlow _ (near (hn i h) ht))
    (fun i h y h' => by obtain ⟨q,hq,rfl⟩ := mem_image.mp h'; exact hg i h q hq)
  refine ⟨hclass.trans h₁,fun hcover => ?_⟩
  rcases X.eq_empty_or_nonempty with rfl|hne
  · have hzero := (Quantum.converges u.field (layer n)).law.empty Z hz
    exact hzero.trans_le (by positivity)
  have hxy (i) (hi : i ∈ X) (q) (hq : q ∈ Y) : d ≤ dist (place i) (place q) :=
    (div_le_iff₀' haj).mpr (hg i hi q hq)
  have hdis : Disjoint X Y := disjoint_left.mpr fun i hi hy => by
    have h := hxy i hi i hy
    rw [dist_self] at h
    linarith only [hd,h]
  have hcut := Cut.barrier hne hd hxy (subset_sdiff.mp hx).2.symm (subset_sdiff.mp hy).2.symm
    hdis hcover
  let T := Cut.lid hne n d
  have hloc : ∀ x ∈ flat X ∪ T, (a j).val * ‖x‖ ≤ r+b := by
    intro x ht
    rcases mem_union.mp ht with ht|ht
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
      exact (hn i hi).trans (le_add_of_nonneg_right hb₀.le)
    obtain ⟨i,hi,h⟩ := Cut.beside hne hd (Cut.lid_surface hne ht)
    exact near (hn i hi) ((le_div_iff₀' haj).mp h)
  have hv' : flat X ∪ T ⊆ V := fun x hx =>
    (mem_distance (by positivity : 0 ≤ κ+1)).mpr ((hloc x hx).trans (by linarith only [hb',hrκ]))
  have hweak : ∀ x ∈ flat X ∪ T, Weak u.field m R x := by
    intro x ht
    refine ⟨fun _ hi => hv (mem_biUnion.mpr ⟨x,hv' ht,hi⟩),fun i hi => hu i ?_⟩
    have h := mul_le_mul_of_nonneg_left (in_cube.mp hi) haj.le
    rw [Nat.cast_mul,Nat.cast_ofNat] at h
    have hb'' : (a j).val * dist i.val x ≤ b :=
      h.trans (by linarith only [hgap,mul_nonneg haj.le (Nat.cast_nonneg (α := ℝ) R)])
    exact (near (hloc x ht) hb'').trans (by linarith)
  have hm' : 0 ≤ m := mul_nonneg (by positivity) (dose_pos z _).le
  have h₃ := hcharge u hcut hr hr' hf hm' henergy
    (fun _ h => ((Cut.lid_covered hne).mono h).thin) hv' hweak (by
      intro x h y h'
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      obtain ⟨q,hq,rfl⟩ := mem_image.mp h'
      linarith only [hdr,hd,hxy i hi q hq])
    (fun x h y h' => lt_of_lt_of_le (by linarith only [hdr,hd])
      (Cut.lid_dist hne hd hxy x h y h'))
  refine (hsmall u hcut (by positivity) h₃).trans (le_trans ?_ h₂)
  have hnn := Cut.info_nonneg u.law (flat Z) (ends_disjoint hcut)
  rw [mul_assoc B (D^2),← mul_pow]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hR' 2) hB.le)) hC)
    (Real.rpow_le_rpow hnn hclass he.le) (Real.rpow_nonneg hnn _) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Mesh
