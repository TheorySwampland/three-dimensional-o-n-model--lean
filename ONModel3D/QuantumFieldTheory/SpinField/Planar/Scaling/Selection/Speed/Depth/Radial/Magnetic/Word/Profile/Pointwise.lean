module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile.Stationary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile.Tracks

/-! Recover a common threshold in the depth from the estimate on
successive refinements. The stationary arc comparison can be proved
for each legal label separately, with arbitrary depth thresholds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile

open Filter Meet Meet.Weight Residue Residue.Restriction
open Network Finset Real
open scoped Topology

variable {κ X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {l : Filter ℕ} {F : Flow.Frame κ} {A : ℕ → ℝ} {N : ℕ → ℕ} {C H : ℝ}
    {v : FormalMultilinearSeries ℝ ℝ X} {k : ℕ} {z : Table.Map F.Tone}
    {p : ℕ → ℕ → F.Tone → X → WordJet.Direction}
    {r : ℕ → F.Tone → ℝ} {G : Arm.Rate}

abbrev Sample (F : Flow.Frame κ) (D : ℕ) := (ℕ × ℕ) × Signal.Part F D

def visits (l : Filter ℕ) (F : Flow.Frame κ) (D : ℕ) : Filter (Sample F D) :=
  comap Prod.fst (atTop.curry l)

theorem refine_term (h : Arm.Stage l F A N p r G C H) (hA : Tendsto A l atTop)
    (hN : Tendsto N l atTop) (D k : ℕ) :
    Tendsto (fun x : Sample F D => Arm.layers p x.1.2 x.1.1 x.2.val k -
      Arm.layers p x.1.2 (N x.1.2) x.2.val k) (visits l F D) (𝓝 0) := by
  obtain ⟨B,hB,c,hc,L,hs⟩ := h.successive k
  let K := ‖(Arm.sample X k).restore‖ * exp (|L| * D)
  have hk : 0 ≤ K := mul_nonneg (norm_nonneg (Arm.sample X k).restore) (exp_pos _).le
  have ht : Tendsto (fun j : ℕ => exp (-c * j)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_mul] using
      tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  have hu := ht.const_mul (K/(1-exp (-c))+K)
  rw [mul_zero] at hu
  have ht' : Tendsto (fun x : Sample F D => x.1.1) (visits l F D) atTop :=
    (tendsto_fst.mono_left curry_le_prod).comp tendsto_comap
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (hu.comp ht')
  rw [visits,eventually_comap,eventually_curry_iff]
  filter_upwards [eventually_ge_atTop (Meet.Weight.start B D)] with j hj
  filter_upwards [hs,hA.eventually_ge_atTop D,hN.eventually_ge_atTop j] with s hs ha hn x hx
  rcases x with ⟨⟨i,m⟩,t⟩
  obtain ⟨hi,hm⟩ := Prod.mk.inj (show (i,m) = (j,s) from hx)
  subst j
  subst s
  have hr : Refines c K i (Arm.layers p m i t.val k) (Arm.layers p m (N m) t.val k) := by
    refine ⟨N m,hn,fun n => Arm.layers p m n t.val k,rfl,?_,fun n hmem => ?_⟩
    · rw [sub_self,norm_zero]
      exact mul_nonneg hk (exp_pos _).le
    have h₁ := ((start_mono hB t.property).trans hj).trans (mem_Ico.mp hmem).1
    have he := hs t.val (t.property.trans ha) n (mem_Ico.mpr ⟨h₁,(mem_Ico.mp hmem).2⟩)
    change ‖Arm.layers p m n t.val k - Arm.layers p m (n+1) t.val k‖ ≤ K * exp (-c * n)
    unfold K
    rw [Arm.layers,Arm.layers,← Arm.represent_sub,mul_assoc,← exp_add]
    refine Arm.represent_bound (exp_pos _).le fun y hy => ?_
    rw [Pi.sub_apply,map_sub]
    refine (he y hy).trans (exp_le_exp.mpr ?_)
    rw [sub_eq_add_neg,neg_mul]
    exact add_le_add (mul_le_mul (le_abs_self _) t.property
      (F.size_nonneg t.val) (abs_nonneg _)) le_rfl
  exact hr.bound hc hk

theorem refine_arc (h : Arm.Stage l F A N p r G C H) (hA : Tendsto A l atTop)
    (hN : Tendsto N l atTop) (D k : ℕ) (v : FormalMultilinearSeries ℝ ℝ X) :
    Tendsto (fun x : Sample F D => arc v k (p x.1.2 x.1.1 x.2.val) -
      arc v k (p x.1.2 (N x.1.2) x.2.val)) (visits l F D) (𝓝 0) :=
  Residue.Depth.difference
    (p := fun x : Sample F D => Arm.layers p x.1.2 x.1.1 x.2.val)
    (q := fun x : Sample F D => Arm.layers p x.1.2 (N x.1.2) x.2.val)
    v (fun i _ => refine_term h hA hN D i)

variable {β : ℝ}

set_option maxHeartbeats 700000 in
theorem pointwise (h : Arm.Stage l F A N p r G C H) (hA : Tendsto A l atTop)
    (hN : Tendsto N l atTop)
    (ht : ∀ t, Tendsto (fun s : ℕ × ℕ => arc v k (p s.2 s.1 t)) (atTop.curry l)
      (𝓝 (Layer.load F β t * z t))) :
    Estimates l F β p v k z := by
  intro D ε hε
  have he := (refine_arc h hA hN D k v).norm
  rw [norm_zero] at he
  have hu := eventually_curry_iff.mp (eventually_comap.mp
    (he.eventually_le_const (half_pos hε)))
  filter_upwards [hu] with j hj t
  have h₁ : Tendsto (fun x : ℕ × ℕ => arc v k (p x.2 x.1 t.val) -
      arc v k (p x.2 (N x.2) t.val)) (atTop.curry l) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    have hb := Metric.tendsto_nhds.mp (refine_arc h hA hN D k v) δ hδ
    filter_upwards [eventually_comap.mp hb] with x hx
    exact hx (x,t) rfl
  have h₂ := (ht t.val).sub h₁
  simp only [sub_sub_cancel,sub_zero] at h₂
  obtain ⟨_,h₃⟩ := (eventually_curry_iff.mp
    (Metric.tendsto_nhds.mp h₂ _ (half_pos hε))).exists
  filter_upwards [hj,h₃] with s hs hv
  have hr : dist (arc v k (p s j t.val)) (arc v k (p s (N s) t.val)) ≤ ε/2 := by
    rw [dist_eq_norm]
    exact hs ((j,s),t) rfl
  exact (dist_triangle _ _ _).trans ((add_le_add hr hv.le).trans_eq (add_halves ε))

open Module
variable {ι : Type} [Fintype ι] {b : Basis ι ℝ X}
    {U : ι → MvPowerSeries ι ℂ} {P : F.Tone → MvPowerSeries ι ℂ}

theorem compares (h : Arm.Stage l F A N p r G C H) (hA : Tendsto A l atTop)
    (hN : Tendsto N l atTop)
    (ht : ∀ a : Terminal.Arc ι, IsLocalHom a → ∀ v : FormalMultilinearSeries ℝ ℝ X,
      v 0 = 0 → Fixed.Represents a (Fixed.chart b v) → ∀ k,
      (∀ i, ∀ j ≤ k, PowerSeries.coeff j (a (U i)) = 0) →
      ∀ t : F.Tone, Tracks (atTop.curry l) k
        (fun s : ℕ × ℕ => path v (p s.2 s.1 t))
        (PowerSeries.C (Complex.ofReal (Layer.load F β t)) * a (P t))) :
    Compares l F β b U p P := by
  intro a ha v hv hr k hk z hz
  refine pointwise h hA hN fun t => ?_
  have he := ht a ha v hv hr k hk t k le_rfl
  simp only [path_coeff,PowerSeries.coeff_C_mul,hz,← Complex.ofReal_mul] at he
  simpa only [Function.comp_def,Complex.ofReal_re,arc] using
    (Complex.continuous_re.tendsto _).comp he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile
end
