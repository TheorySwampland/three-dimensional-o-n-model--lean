module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Probe.Position
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Probe.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Regime
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Rounding
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Schedule

/-! Uniform geometry of the table of all marks and the much smaller
tables used in rigid motion estimates. The phase bound is only imposed
on the half-open cube carrying the public law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain.Marked

open Critical NonGaussian Scaling Filter QFTInfra.Foundation
open Response (mesh mesh_val)
open Mesh.Root (Nets)
open scoped Topology

open Response.Root (phaseIn radial_position Regime)
open Scaling.Collision (norm_le_radius)
open Scaling.Collision.Ring (radius_le_two_norm)

variable {N : Nets} {b : Bool} {w : Nets.Sample} {n L k : ℕ}
    {D h A α κ : ℝ} {l : Filter (ℝ × ℕ)}

theorem root_position (hw : phaseIn b w) (hℓ : N.length b = n*h)
    (hn : 0 < n) (hh : 0 < h) (hu : h ≤ 1) (hD : 0 ≤ D)
    (i : Grid.Net.Index N.k ((D+4)/h)) :
    radius ((mesh n).val • N.point w (b,i.val)) ≤ 2 * (100 * (D+4) + 1) := by
  have ht : 1 ≤ (D+4)/h := (one_le_div hh).mpr (by linarith)
  have he := norm_le_norm_sub_add (N.point w (b,i.val)) (N.point w (b,0))
  have hb := (norm_le_radius _).trans ((radial_position N b w ht i.val).mp i.property)
  refine (radius_le_two_norm _).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  rw [norm_smul, Real.norm_of_nonneg (mesh n).property.le, mesh_val hn,
    inv_mul_le_iff₀ (by positivity)]
  refine he.trans ((add_le_add hb (hw.zero N)).trans ?_)
  rw [hℓ, mul_add (n:ℝ) (100*(D+4)) 1, mul_one]
  exact add_le_add (le_of_eq (by field_simp))
    (mul_le_of_le_one_right (Nat.cast_nonneg _) hu)

theorem positioned (s : Regime l) (hα : 0 < α)
    (u : Response.Test) (hD : 0 ≤ D) :
    ∀ᶠ t in l, ∀ (N : Nets) (b : Bool) (w : Nets.Sample),
      N.length b = t.2*t.1 → phaseIn b w →
      ∀ x ∈ tsupport ⇑u.left, ∀ y ∈ tsupport ⇑u.right,
        Positioned N b w t.2 (reportSize α t.2) ((D+4)/t.1) x y := by
  obtain ⟨R,_,hR⟩ := (u.compact_left.isCompact.union u.compact_right.isCompact).isBounded.exists_pos_norm_le
  have he : Tendsto (fun n => Real.exp (reportSize α n : ℝ) / 32) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.comp (Mesh.tendsto_size hα))).atTop_div_const
      (by norm_num : (0:ℝ) < 32)
  filter_upwards [s.lattice.eventually (eventually_gt_atTop 0),
    s.physical.eventually Response.Coarse.positive, s.physical.eventually Response.Coarse.small,
    s.lattice.eventually (he.eventually_ge_atTop (2*(100*(D+4)+1))),
    s.lattice.eventually (he.eventually_ge_atTop (2*R))]
      with t hn hh hu hb hr N b w hℓ hw x hx y hy
  refine ⟨fun i => (root_position hw hℓ hn hh hu hD i).trans hb,fun j => ?_⟩
  refine (radius_le_two_norm _).trans ((mul_le_mul_of_nonneg_left (hR _ ?_) zero_le_two).trans hr)
  fin_cases j
  · exact Or.inl hx
  · exact Or.inr hy

theorem short_size (hk : 4 ≤ (k:ℝ)) {M : ℝ} (hM : 1 ≤ M) :
    (Fintype.card ((Grid.Net.Index k (2*M) ⊕ Fin 2) × Fin 2) : ℝ) ≤
      (8 * Grid.Net.capacity k + 4) * M ^ 3 := by
  have he := Grid.Net.channels (by linarith : 1 ≤ (k:ℝ)) (by linarith : 1 ≤ 2*M)
  simp only [Grid.dimension,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,
    Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at he ⊢
  linarith only [he,one_le_pow₀ hM (n := 3)]

/-- Both the prescribed report spacing and every fixed positive
spacing eventually dominate the same lower envelope. -/
def Slow (l : Filter (ℝ × ℕ)) (α κ : ℝ) : Prop :=
  ∀ᶠ t in l, reportScale α κ t.2 ≤ t.1

theorem slow_along (α κ : ℝ) :
    Slow (Response.Root.along (reportScale α κ)) α κ := by
  rw [Slow, Response.Root.along, eventually_map]
  exact Eventually.of_forall fun _ => le_rfl

theorem slow_successive (p : Parameters α κ) :
    Slow Response.Root.successive α κ := by
  rw [Slow, Response.Root.successive, eventually_curry_iff]
  filter_upwards [Response.Coarse.positive] with h hh
  exact (reportScale_bound p.alpha p.kappa).tendsto_zero.eventually_le_const hh

theorem dimension_le (s : Regime l) (p : Parameters α κ) (hs : Slow l α κ)
    (hk : 4 ≤ (k:ℝ)) (hA : 0 < A) (hsize : κ * A * 3 < 1) :
    ∀ᶠ t in l, (Fintype.card
      ((Grid.Net.Index k (2 * depth A t.1) ⊕ Fin 2) × Fin 2) : ℝ) ≤ reportSize α t.2 := by
  have hC := Grid.Net.capacity_pos k
  have hf := Nets.fits p hA hsize (by positivity : 0 ≤ 8 * Grid.Net.capacity k + 4)
  filter_upwards [s.lattice.eventually hf, hs, s.physical.eventually Response.Coarse.positive,
    s.physical.eventually Response.Coarse.small, s.physical.eventually (Response.Coarse.depth_large hA.le)]
    with t ht hh hp hu hd
  have hx : depth A t.1 ≤ depth A (reportScale α κ t.2) := by
    have hy : 0 ≤ Real.log (1 / t.1) := Real.log_nonneg ((one_le_div hp).mpr hu)
    exact Real.rpow_le_rpow (by positivity)
      (add_le_add_right (Real.log_le_log (by positivity)
        (one_div_le_one_div_of_le (reportScale_pos ..) hh)) _) hA.le
  exact (short_size hk hd).trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (zero_le_one.trans hd) hx 3) (by positivity)).trans ht)

section

open Variation
open MeasureTheory
open QFTInfra.WightmanAxiom (JointDistribution)

variable {ν : Grid.Law} {z : Spacing → Spacing} {S : LatticeFamily}
    {μ : FieldLaw 2} {M : MomentFamily 2} {J : JointDistribution 2 (Fin 2)}
    {K : Critical.Interaction.Kernel 2} {Δ : ℝ}

theorem large_pitch (p : Parameters α κ) {n : ℕ} {h : ℝ}
    (hh : reportScale α κ n ≤ h) (hn : 1 ≤ (reportSize α n : ℝ)) :
    1 ≤ h * Real.exp (reportSize α n : ℝ) := by
  let L := (reportSize α n : ℝ)
  have he : L ^ κ ≤ L :=
    (Real.rpow_le_rpow_of_exponent_le hn p.kappa_lt.le).trans_eq (Real.rpow_one L)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le)
  rw [reportScale, ← Real.exp_add]
  exact Real.one_le_exp (by change 0 ≤ -(L ^ κ) + L; linarith only [he])

theorem setting (s : Regime l) (p : Parameters α κ) (hs : Slow l α κ)
    (W : Grid.Window) (hk : 4 ≤ (k:ℝ))
    (hc : ∃ b : ℝ, ∀ R ≥ b, ∀ D ≥ b, Rotation.Control ν R D)
    (hr : Nets.Planes ν α)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M J K Δ) :
    ∀ᶠ t in l, Setting ν W z k t.2 t.1 (Nets.angular t.2) (reportSize α t.2) := by
  obtain ⟨ε,hε,hb⟩ := eventually_height hν hS h
  have hl : Tendsto (fun t : ℝ × ℕ => (reportSize α t.2 : ℝ)) l atTop :=
    tendsto_natCast_atTop_atTop.comp ((Mesh.tendsto_size p.alpha).comp s.lattice)
  have hv := modest radial (by norm_num : (4:ℝ) ≤ 4)
  filter_upwards [s.lattice.eventually (eventually_gt_atTop 0),
    s.physical.eventually Response.Coarse.positive,
    s.physical.eventually Response.Coarse.small, hs,
    hl.eventually_ge_atTop 1,
    s.lattice.eventually (Nets.schedule W p hk hc hr),
    hl.eventually (modest W hk), hl.eventually_ge_atTop (Report.floorCost radial 4),
    hl.eventually hv, s.lattice.eventually hb,
    s.physical.eventually (Response.Coarse.tendsto_spacing.eventually_le_const hε)]
      with t hn hp hu hh h₁ hd hW hR hV hb' ht
  refine ⟨hn,hp,hu,large_pitch p hh h₁,hd _ ?_,hW,hR,hV,hb' _ hp ht⟩
  exact (div_le_self (show 0 ≤ Mesh.length (reportScale α κ) t.2 from
    mul_nonneg (Nat.cast_nonneg _) (reportScale_pos ..).le) one_le_two).trans
    (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _))

end

variable {ν : Grid.Law} {z : Spacing → Spacing} {S : LatticeFamily}
    {μ : FieldLaw 2} {M : MomentFamily 2} {J : QFTInfra.WightmanAxiom.JointDistribution 2 (Fin 2)}
    {K : Critical.Interaction.Kernel 2} {Δ a B : ℝ}

structure Available (ν : Grid.Law) (W : Grid.Window) (z : Spacing → Spacing)
    (k : ℕ) (A a B D : ℝ) (u : Response.Test) (n : ℕ) (h E : ℝ) (L : ℕ) : Prop where
  setting : Setting ν W z k n h E L
  rate : 32 ≤ a * (L:ℝ)
  budget : B ≤ (L:ℝ)
  dimension : (Fintype.card
    ((Grid.Net.Index k (2 * depth A h) ⊕ Fin 2) × Fin 2) : ℝ) ≤ (L:ℝ)
  depth_le : depth A h ≤ (L:ℝ)
  motion : Response.Probe.MotionAt L
  positioned : ∀ (N : Nets) (b : Bool) (w : Nets.Sample),
    N.length b = n*h → phaseIn b w →
    ∀ x ∈ tsupport ⇑u.left, ∀ y ∈ tsupport ⇑u.right,
      Positioned N b w n L ((D+4)/h) x y

theorem available (s : Regime l) (p : Parameters α κ) (hs : Slow l α κ)
    (W : Grid.Window) (hk : 4 ≤ (k:ℝ))
    (hc : ∃ b : ℝ, ∀ R ≥ b, ∀ E ≥ b, Rotation.Control ν R E)
    (hr : Nets.Planes ν α)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M J K Δ)
    (hA : 0 < A) (hsize : κ * A * 3 < 1) (ha : 0 < a) (B : ℝ)
    (u : Response.Test) (hD : 0 ≤ D) :
    ∀ᶠ t in l, Available ν W z k A a B D u t.2 t.1 (Nets.angular t.2) (reportSize α t.2) := by
  have hl : Tendsto (fun t : ℝ × ℕ => (reportSize α t.2 : ℝ)) l atTop :=
    tendsto_natCast_atTop_atTop.comp ((Mesh.tendsto_size p.alpha).comp s.lattice)
  have hf := Nets.fits p hA hsize (C := 1) zero_le_one
  filter_upwards [setting s p hs W hk hc hr hν hS h,
    (hl.const_mul_atTop ha).eventually_ge_atTop 32, hl.eventually_ge_atTop B,
    dimension_le s p hs hk hA hsize, hl.eventually Response.Probe.eventually_motionAt,
    positioned s p.alpha u hD, s.lattice.eventually hf, hs,
    s.physical.eventually (Response.Coarse.depth_large hA.le)]
    with t hset hrate hbudget hcard hmotion hpos hfit hslow hd
  refine ⟨hset,hrate,hbudget,hcard,?_,hmotion,hpos⟩
  have hx : depth A t.1 ≤ depth A (reportScale α κ t.2) := by
    have hp := hset.fraction
    have hy : 0 ≤ Real.log (1 / t.1) := Real.log_nonneg ((one_le_div hp).mpr hset.small)
    exact Real.rpow_le_rpow (by positivity)
      (add_le_add_right (Real.log_le_log (by positivity)
        (one_div_le_one_div_of_le (reportScale_pos ..) hslow)) _) hA.le
  rw [one_mul] at hfit
  exact hx.trans ((le_self_pow₀ (hd.trans hx) (by decide : (3:ℕ) ≠ 0)).trans hfit)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain.Marked
end
