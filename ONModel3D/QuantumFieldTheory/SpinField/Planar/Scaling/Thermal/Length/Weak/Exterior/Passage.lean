module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Exterior.Absorb
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Exterior.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Exterior.Reflect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Label.Square.Axis

@[expose] public section
noncomputable section

/-! The hard field on a whole shell is bounded by its finitely many reflected face tests. Patches and the number of them are independent of the large free volume. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open StatisticalMechanics.PhaseDiagram NonGaussian Bridge
open Thermal.Ring
open Ring.Patch (inclusion fixed)
open Ring.Lattice.Certificate (echo)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open Stress.Fixed.Construction.WallGate (ExteriorPin)
open Critical (mem_box_norm)

namespace Exterior

variable {K R M : ℕ} {β D C : ℝ}

theorem finite_shell (hp : ExteriorPin C) (hb : β ∈ Set.Ioc 0 betaChi)
    (hK : 32 ≤ K) (hR : 1 ≤ R) (hM : K*R ≤ M)
    (x v : ↥(box M)) (hx : x.val ∈ box (2*R)) (hv : v.val ∈ box (2*R))
    (hD : 0 ≤ D)
    (he : ∀ n : Normal, ∀ k : ℤ, k.natAbs = 21*R →
      C * echo (XY.freeState β) n k (signal x.val v.val) ≤ D^2)
    (hpos : 0 < response (freeGraph hb.1.le (box M)) 1 x v)
    (hm : let g := freeGraph hb.1.le (box M)
          4 * fixed g x (rim hM) * fixed g v (rim hM) ≤ response g 1 x v) :
    hard (freeGraph hb.1.le (box M)) (rim hM) x v ≤ 2 * (patches K * D) := by
  let g := freeGraph hb.1.le (box M)
  let ι := inclusion (Critical.Cut.box_subset hM)
  let P := fun j => (Face.part K R j).map ι
  have hs (j) : P j ⊆ rim hM := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hy
    exact Finset.mem_map_of_mem ι (Face.subset K R j hz)
  have hc (y) (hy : y ∈ rim hM) : ∃ j, y ∈ P j := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨j,hj⟩ := Face.cover hK hR hz
    exact ⟨j,Finset.mem_map_of_mem ι hj⟩
  have hv' (y : ↥(box M)) (hy : y.val ∈ box (2*R)) :
      y.val ∈ (Face.inner K R).image Subtype.val :=
    Finset.mem_image.mpr ⟨⟨y.val,Critical.Cut.box_subset
      (Nat.mul_le_mul_right _ (show 2 ≤ K by omega)) hy⟩,Face.mem_inner.mpr hy,rfl⟩
  have h (j : Face.Index K) : hard g (P j) x v ≤ D := by
    let n := Normal.axis j.1.1
    obtain ⟨k,hk,hside,hfar⟩ := plane hK R j
    have him : (P j).image Subtype.val = (Face.part K R j).image Subtype.val := by
      unfold P
      rw [Finset.map_eq_image,Finset.image_image]
      rfl
    refine le_trans (hard_bound hp hb hR (Face.center K R j) (P j) x v
      (hv' _ hx) (hv' _ hv) (n := n) (k := k) ?_ ?_ ?_)
      ((Real.sqrt_le_iff).mpr ⟨hD,he n k hk⟩)
    · rwa [him]
    · rw [him]
      exact fun _ hy => Face.part_radius K R j hy
    · rwa [him]
  refine (hard_split g P hs hc x v hpos hm).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Face.card] using
    (Finset.sum_le_sum (s := Finset.univ) fun j _ => h j)

theorem rim_far (hK : 32 ≤ K) (hR : 1 ≤ R) (hM : K*R ≤ M)
    (x : ↥(box M)) (hx : x.val ∈ box (2*R))
    (y : ↥(box M)) (hy : y ∈ rim hM) :
    (↑(K*R:ℕ):ℝ) ≤ 4 * ‖y.val-x.val‖ := by
  have h₀ := (outside_mem y).mp ((rim_mem hM y).mp hy).1
  rw [mem_box_norm,not_le] at h₀
  have h₁ : K*R ≤ (K-1)*R-1+1+R := by
    rw [Nat.sub_mul,Nat.one_mul]
    have := Nat.mul_le_mul_right R hK
    omega
  have h₂ : (↑(K*R:ℕ):ℝ) ≤ ↑((K-1)*R-1:ℕ) + 1 + R := by exact_mod_cast h₁
  have h₃ : 32 * (R:ℝ) ≤ ↑(K*R:ℕ) := by exact_mod_cast Nat.mul_le_mul_right R hK
  have h₄ := mem_box_norm.mp hx
  rw [Nat.cast_mul,Nat.cast_two] at h₄
  linarith only [h₀,h₂,h₃,h₄,norm_le_norm_sub_add y.val x.val,
    show (1:ℝ) ≤ R by exact_mod_cast hR]

def arm (C : ℝ) := Real.sqrt (88^3 * (1+C))

theorem arm_pos (hC : 0 ≤ C) : 0 < arm C := by
  unfold arm
  positivity

theorem rim_upper (hp : ExteriorPin C) (hC : 0 ≤ C) (hb : β ∈ Set.Ioc 0 betaChi)
    (hK : 32 ≤ K) (hR : 1 ≤ R) (hM : K*R ≤ M) {r : ℕ} (hr : 1 ≤ r) (hr' : r ≤ K*R)
    (x : ↥(box M)) (hx : x.val ∈ box (2*R)) :
    fixed (freeGraph hb.1.le (box M)) x (rim hM) ≤ arm C * level β r :=
  remote hp hC hb hr _ _ fun y hy => (Nat.cast_le.mpr hr').trans (rim_far hK hR hM x hx y hy)

theorem small (hp : ExteriorPin C) (hC : 0 ≤ C) (hb : β ∈ Set.Ioc 0 betaChi)
    (hK : 32 ≤ K) (hR : 1 ≤ R) (hM : K*R ≤ M) {r : ℕ} (hr : 1 ≤ r) (hr' : r ≤ K*R)
    (x v : ↥(box M)) (hx : x.val ∈ box (2*R)) (hv : v.val ∈ box (2*R))
    (h : 4 * arm C ^ 2 * (X β r / (r:ℝ)^3) ≤ response (freeGraph hb.1.le (box M)) 1 x v) :
    let g := freeGraph hb.1.le (box M)
    4 * fixed g x (rim hM) * fixed g v (rim hM) ≤ response g 1 x v := by
  intro g
  rw [mul_assoc]
  have he := rim_upper hp hC hb hK hR hM hr hr'
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (he x hx) (he v hv) (fixed_nonneg ..)
      (mul_pos (arm_pos hC) (level_pos hb hr)).le) (by norm_num : (0:ℝ) ≤ 4)) ?_
  rwa [← sq,mul_pow,level_sq hb,← mul_assoc]

end Exterior
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

/-! Apply the mixed estimate twice to the four-point function on the wired shell. The comparison term is the actual free four-point function at the same inverse temperature. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open StatisticalMechanics.PhaseDiagram NonGaussian Bridge Arrival
open Thermal.Ring (identify patches)
open Ring.Patch (oneRoot fixed)
open Ring.Lattice.Certificate (echo)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open Stress.Fixed.Construction.WallGate (ExteriorPin)

namespace Exterior

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]

theorem identified_four (g : Bridge.Graph V E) (S : Finset V) (x v w : V)
    (hx : x ∉ S) (hv : v ∉ S) (hw : w ∉ S) :
    four (identify g (oneRoot S)) (some v) (some w) (some x) (some x) 1 ≤
      four g v w x x 1 + fixed g w S * hard g S x v + hard g S x w * fixed g v S := by
  have h (j : V) (hj : j ∉ S) := show oneRoot S j = some j from ite_eq_right hj
  have ht : ∀ j : Option V, j ≠ none → erase j = 1 := by
    rintro (_|j) hn
    · exact (hn rfl).elim
    rfl
  unfold hard
  rw [← response_eq_fixed,← response_eq_fixed,h _ hx,h _ hv,h _ hw]
  rw [comm _ _ (some x) (some w) none]
  exact (across _ erase_nonneg erase_le ht (some x) (some v) (some w)
    (Option.some_ne_none x)).trans
      (add_le_add (add_le_add (erased_le g S x v w) le_rfl) le_rfl)

variable {K R M s L : ℕ} {β D C : ℝ}

def DipoleFloor (β : ℝ) (M L s : ℕ) (C : ℝ) (hb : 0 ≤ β) (x v : ↥(box M)) : Prop :=
  0 < response (freeGraph hb (box M)) 1 x v ∧
    4 * arm C ^ 2 * (X β (L*s) / (↑(L*s:ℕ):ℝ)^3) ≤ response (freeGraph hb (box M)) 1 x v

theorem core (hp : ExteriorPin C) (hC : 0 ≤ C) (hb : β ∈ Set.Ioc 0 betaChi)
    (hK : 32 ≤ K) (hL : 1 ≤ L) (hs : 1 ≤ s) (hR : 1 ≤ R)
    (hl : L*s ≤ K*R) (hM : K*R ≤ M) (hD : 0 ≤ D)
    (x v w : ↥(box M)) (hx : x.val ∈ box (2*R))
    (hv : v.val ∈ box (2*R)) (hw : w.val ∈ box (2*R))
    (he : ∀ n : Normal, ∀ k : ℤ, k.natAbs = 21*R →
      C * echo (XY.freeState β) n k (signal x.val v.val) ≤ D^2)
    (hf : ∀ n : Normal, ∀ k : ℤ, k.natAbs = 21*R →
      C * echo (XY.freeState β) n k (signal x.val w.val) ≤ D^2)
    (hy : DipoleFloor β M L s C hb.1.le x v) (hz : DipoleFloor β M L s C hb.1.le x w) :
    four (identify (freeGraph hb.1.le (box M)) (oneRoot (rim hM)))
      (some v) (some w) (some x) (some x) 1 ≤
      fourPoint (XY.freeState β) x.val x.val v.val w.val +
        4 * arm C * level β s * patches K * D := by
  let g := freeGraph hb.1.le (box M)
  have ho (y : ↥(box M)) (hy : y.val ∈ box (2*R)) : y ∉ rim hM :=
    fun h => outside_miss hK hR hy ((rim_mem hM y).mp h).1
  have h₁ := small hp hC hb hK hR hM (one_le_mul_of_one_le_of_one_le hL hs) hl x
  have h₂ := finite_shell hp hb hK hR hM x v hx hv hD he hy.1 (h₁ v hx hv hy.2)
  have h₃ := finite_shell hp hb hK hR hM x w hx hw hD hf hz.1 (h₁ w hx hw hz.2)
  have h₄ := rim_upper hp hC hb hK hR hM hs ((Nat.le_mul_of_pos_left _ hL).trans hl)
  have h₅ : 0 ≤ arm C * level β s := (mul_pos (arm_pos hC) (level_pos hb hs)).le
  have h₆ : 0 ≤ 2 * (patches K * D) := by unfold patches; positivity
  have ha := (four_le_free hb.1.le v w x x).trans_eq (fourPoint_swap ..)
  have h₇ : 0 ≤ hard g (rim hM) x v := four_nonneg ..
  refine (identified_four g (rim hM) x v w (ho x hx) (ho v hv) (ho w hw)).trans ?_
  refine le_trans (add_le_add (add_le_add ha (mul_le_mul (h₄ w hw) h₂ h₇ h₅))
    (mul_le_mul h₃ (h₄ v hv) (fixed_nonneg ..) h₆)) ?_
  exact le_of_eq (by ring)

end Exterior
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

/-! Compare the original merged graph with an arbitrarily large centered free box. A positive full-space dipole at each of two fixed displacements supplies both finite-volume floors simultaneously. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram NonGaussian Bridge Arrival
open Critical (mem_box_norm)
open Thermal.Ring (identify patches)
open Ring.Patch (oneRoot)
open Ring.Lattice.Certificate (echo)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open Stress.Fixed.Construction.WallGate (ExteriorPin)

namespace Exterior

variable {K N L s : ℕ} {β : Band} {D C : ℝ}

theorem eventual_floor (hC : 0 ≤ C) (hL : 1 ≤ L) (hs : 1 ≤ s) {v : Site}
    (h : 8 * arm C ^ 2 * (X β (L*s) / (↑(L*s:ℕ):ℝ)^3) ≤ spinTwoPoint (XY.freeState β) v) :
    ∀ᶠ M in atTop, ∀ x y : ↥(box M), x.val = 0 → y.val = v →
      DipoleFloor β M L s C (in_band β.property).1.le x y := by
  have hb := in_band β.property
  have ha := arm_pos hC
  have h₁ := one_le_mul_of_one_le_of_one_le hL hs
  have hu : 0 < X β (L*s) / (↑(L*s:ℕ):ℝ)^3 :=
    div_pos (positive hb _) (pow_pos (Nat.cast_pos.mpr h₁) _)
  have hh : 4 * arm C ^ 2 * (X β (L*s) / (↑(L*s:ℕ):ℝ)^3) <
      spinTwoPoint (XY.freeState β) (v - 0) := by
    rw [sub_zero]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_right (by norm_num : (4:ℝ) < 8) (pow_pos ha _)) hu) h
  filter_upwards [(tendsto_freeResponse hb.1.le eventually_subset_box 0 v).eventually_const_lt hh] with M hm
  intro x y hx hy
  rw [← hx,← hy,freeResponse,dite_eq_left ⟨x.property,y.property⟩] at hm
  exact ⟨lt_trans (by positivity) hm,hm.le⟩

theorem passage (hp : ExteriorPin C) (hC : 0 ≤ C) (hK : 32 ≤ K)
    (hL : 1 ≤ L) (hl : L ≤ K) (hs : 1 ≤ s) (hD : 0 ≤ D)
    (S : Finset ↥(box N)) (x v w : ↥(box N))
    (hS : ∀ y ∈ S, (↑(K*(8*s):ℕ):ℝ) ≤ ‖y.val-x.val‖)
    (hv : v.val - x.val ∈ box (6*s)) (hw : w.val - x.val ∈ box (6*s))
    (h₁ : 8 * arm C ^ 2 * (X β (L*s) / (↑(L*s:ℕ):ℝ)^3) ≤
      spinTwoPoint (XY.freeState β) (v.val-x.val))
    (h₂ : 8 * arm C ^ 2 * (X β (L*s) / (↑(L*s:ℕ):ℝ)^3) ≤
      spinTwoPoint (XY.freeState β) (w.val-x.val))
    (he : ∀ n : Normal, ∀ k : ℤ, k.natAbs = 21*(8*s) →
      C * echo (XY.freeState β) n k (signal 0 (v.val-x.val)) ≤ D^2)
    (hf : ∀ n : Normal, ∀ k : ℤ, k.natAbs = 21*(8*s) →
      C * echo (XY.freeState β) n k (signal 0 (w.val-x.val)) ≤ D^2)
    {q : Option ↥(box N) → ℝ} (hq : q ≤ 1) :
    four (identify (freeGraph (in_band β.property).1.le (box N)) (oneRoot S))
      (some v) (some w) (some x) (some x) q ≤
      fourPoint (XY.freeState β) x.val x.val v.val w.val +
        4 * arm C * level β s * patches K * D := by
  have hb := in_band β.property
  have hR : 1 ≤ 8*s := by omega
  obtain ⟨M,hM,hN,hy,hz⟩ := ((eventually_ge_atTop (K*(8*s))).and
    ((eventually_ge_atTop (2*N)).and ((eventual_floor hC hL hs h₁).and
      (eventual_floor hC hL hs h₂)))).exists
  have h_le : 6*s ≤ K*(8*s) := by
    have := Nat.mul_le_mul_right (8*s) hK
    omega
  have h₀ : (0 : Site) ∈ box M := by rw [mem_box_norm,norm_zero]; positivity
  let x' : ↥(box M) := ⟨0,h₀⟩
  let v' : ↥(box M) := ⟨_,Critical.Cut.box_subset (h_le.trans hM) hv⟩
  let w' : ↥(box M) := ⟨_,Critical.Cut.box_subset (h_le.trans hM) hw⟩
  have hx : x'.val ∈ box (2*(8*s)) := by
    change (0 : Site) ∈ _
    rw [mem_box_norm,norm_zero]
    positivity
  have hv' : v'.val ∈ box (2*(8*s)) := Critical.Cut.box_subset (by omega : 6*s ≤ 2*(8*s)) hv
  have hw' : w'.val ∈ box (2*(8*s)) := Critical.Cut.box_subset (by omega : 6*s ≤ 2*(8*s)) hw
  have hl' : L*s ≤ K*(8*s) := (Nat.mul_le_mul_right s hl).trans
    (Nat.mul_le_mul_left K (by omega))
  have hd := transfer hb.1.le hK hR hM hN S x v w hS x' v' w' rfl rfl rfl hv' hw'
  have h := core hp hC hb hK hL hs hR hl' hM hD x' v' w' hx hv' hw' he hf
    (hy x' v' rfl rfl) (hz x' w' rfl rfl)
  rw [Return.Label.center (Return.Active.band β) x.val v.val w.val]
  refine le_trans ?_ (hd.trans h)
  exact Sector.residual_mono _ hq _ _

end Exterior
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
