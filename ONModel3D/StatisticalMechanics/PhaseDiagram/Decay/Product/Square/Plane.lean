module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Square.Pair
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Square.Ball

/-! Two transverse coordinates, the second circle plane in
infrared/plane-pair.md, computation in each block. The order of the copies
is reversed, so the first copy has the phase of the product and the smaller
radius in the normal order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Square

open MeasureTheory
open QuantumFieldTheory.SpinField.Critical.Charge
open scoped InnerProductSpace ComplexConjugate

variable {N : ℕ+} {i j : Fin N}

/-- The point with the norm of `u` and the phase `c`. -/
def place (e : Transverse i j ≃ₗᵢ[ℝ] ℂ) (c : Circle) (u : Disc i j) : Disc i j :=
  ⟨e.symm ((c : ℂ) * (‖u.val‖ : ℂ)),by
    rw [Metric.mem_closedBall,dist_zero_right,e.symm.norm_map,norm_mul,Circle.norm_coe,one_mul,
      Complex.norm_real,norm_norm]
    exact disc_norm_le u⟩

variable (e : Transverse i j ≃ₗᵢ[ℝ] ℂ)

theorem norm_place (c : Circle) (u : Disc i j) : ‖(place e c u).val‖ = ‖u.val‖ := by
  change ‖e.symm _‖ = _
  rw [e.symm.norm_map,norm_mul,Circle.norm_coe,one_mul,Complex.norm_real,norm_norm]

theorem continuous_place : Continuous fun q : Circle × Disc i j => place e q.1 q.2 := by
  apply Continuous.subtype_mk
  exact e.symm.continuous.comp ((continuous_subtypeVal.comp continuous_fst).mul
    (Complex.continuous_ofReal.comp (continuous_subtypeVal.comp continuous_snd).norm))

/-- Multiplication by a phase in the transverse plane. -/
def twist (c : Circle) : Transverse i j ≃ₗᵢ[ℝ] Transverse i j :=
  (e.trans (XY.phaseMul c)).trans e.symm

theorem move_twist (u : Disc i j) : ∃ a : Circle, ∀ c, move (twist e c) u = place e (c*a) u := by
  have hn : ‖e u.val‖ = ‖u.val‖ := e.norm_map _
  by_cases hu : ‖u.val‖ = 0
  · refine ⟨1,fun c => Subtype.ext ?_⟩
    change e.symm ((c : ℂ) * e u.val) = e.symm (_ * _)
    rw [hu,norm_eq_zero.mp (hn.trans hu)]
    simp
  · have hz : (‖u.val‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu
    refine ⟨⟨e u.val / (‖u.val‖ : ℂ),?_⟩,fun c => Subtype.ext ?_⟩
    · change _ ∈ Metric.sphere (0 : ℂ) 1
      rw [Metric.mem_sphere,dist_zero_right,norm_div,hn,Complex.norm_real,norm_norm,div_self hu]
    · change e.symm ((c : ℂ) * e u.val) = e.symm (((c : ℂ) * (e u.val / (‖u.val‖ : ℂ))) * _)
      rw [mul_assoc,div_mul_cancel₀ _ hz]

theorem continuous_twist : Continuous fun q : Circle × Disc i j => move (twist e q.1) q.2 := by
  apply Continuous.subtype_mk
  exact e.symm.continuous.comp ((continuous_subtypeVal.comp continuous_fst).mul
    (e.continuous.comp (continuous_subtypeVal.comp continuous_snd)))

theorem place_preserving : MeasurePreserving (fun q : Circle × Disc i j => place e q.1 q.2)
    (XY.uniform.prod (discLaw i j)) (discLaw i j) := by
  let g (c : Circle) (u : Disc i j) := move (twist e c) u
  have hg : Measurable (Function.uncurry g) := (continuous_twist e).measurable
  have hp := joint_preserving (α := XY.uniform) hg fun c => move_preserving (twist e c)
  have hm := (continuous_place e).measurable
  refine ⟨hm,Measure.ext fun A hA => ?_⟩
  rw [← hp.measure_preimage hA.nullMeasurableSet,Measure.map_apply hm hA,
    Measure.prod_apply_symm (hm hA),Measure.prod_apply_symm (hp.measurable hA)]
  refine lintegral_congr fun u => ?_
  obtain ⟨a,ha⟩ := move_twist e u
  have hs : (fun c => (c,u)) ⁻¹' ((fun q : Circle × Disc i j => g q.1 q.2) ⁻¹' A) =
      (fun c => c*a) ⁻¹' ((fun c => (c,u)) ⁻¹' ((fun q : Circle × Disc i j => place e q.1 q.2) ⁻¹' A)) := by
    ext c
    change move (twist e c) u ∈ A ↔ place e (c*a) u ∈ A
    rw [ha]
  exact ((congrArg XY.uniform hs).trans (measure_preimage_mul_right _ _ _)).symm

theorem inner_place (c d : Circle) (u w : Disc i j) :
    ⟪(place e c u).val,(place e d w).val⟫_ℝ = ‖u.val‖ * ‖w.val‖ * XY.re (c/d) := by
  change ⟪e.symm _,e.symm _⟫_ℝ = _
  rw [e.symm.inner_map_map,real_inner_comm,Complex.inner,XY.re,div_eq_mul_inv,Circle.coe_mul,
    Circle.coe_inv_eq_conj,← Complex.re_ofReal_mul]
  congr 1
  simp only [map_mul,Complex.conj_ofReal,Complex.ofReal_mul]
  ring

/-- The product and the quotient of two phases. -/
def angle : Circle × Circle →* Circle × Circle where
  toFun p := (p.1*p.2,p.1/p.2)
  map_one' := by simp
  map_mul' p q := by simp only [Prod.fst_mul,Prod.snd_mul,mul_div_mul_comm,mul_mul_mul_comm,Prod.mk_mul_mk]

theorem angle_preserving :
    MeasurePreserving angle (XY.uniform.prod XY.uniform) (XY.uniform.prod XY.uniform) := by
  have hc : Continuous angle := by
    change Continuous fun p : Circle × Circle => (p.1*p.2,p.1/p.2)
    fun_prop
  refine MonoidHom.measurePreserving hc ?_ rfl
  rintro ⟨a,b⟩
  obtain ⟨w,hw⟩ := XY.exists_square_root (a/b)
  refine ⟨(b*w,w),?_⟩
  change (b*w*w,b*w/w) = (a,b)
  rw [mul_div_cancel_right,mul_assoc,hw,mul_div_cancel]

/-- The two transverse points with reversed order of the copies. -/
def spin (a b : Circle) (p : Disc i j × Disc i j) : Disc i j × Disc i j :=
  (place e (a*b) p.1,place e (a/b) p.2)

theorem continuous_spin : Continuous fun q : (Circle × Circle) × (Disc i j × Disc i j) =>
    spin e q.1.1 q.1.2 q.2 := by
  have h1 : Continuous fun q : (Circle × Circle) × (Disc i j × Disc i j) => (q.1.1*q.1.2,q.2.1) := by
    fun_prop
  have h2 : Continuous fun q : (Circle × Circle) × (Disc i j × Disc i j) => (q.1.1/q.1.2,q.2.2) := by
    fun_prop
  exact ((continuous_place e).comp h1).prodMk ((continuous_place e).comp h2)

theorem spin_preserving : MeasurePreserving
    (fun q : (Circle × Circle) × (Disc i j × Disc i j) => spin e q.1.1 q.1.2 q.2)
    ((XY.uniform.prod XY.uniform).prod ((discLaw i j).prod (discLaw i j)))
    ((discLaw i j).prod (discLaw i j)) := by
  have h1 := angle_preserving.prod (MeasurePreserving.id ((discLaw i j).prod (discLaw i j)))
  have h2 := shuffle_preserving (μ := XY.uniform) (ν := XY.uniform) (ρ := discLaw i j)
    (τ := discLaw i j)
  have h3 := ((place_preserving e).prod (place_preserving e)).comp (h2.comp h1)
  exact h3

theorem plane_block : IsBlock XY.uniform (spin e) {p | ‖p.1.val‖ ≤ ‖p.2.val‖} where
  continuous := continuous_spin e
  preserving := spin_preserving e
  first _ _ _ := norm_place _ _ _
  second _ _ _ := norm_place _ _ _
  order _ hp := hp
  normal p := by
    have hs (f : ℤˣ) (g : ℤˣ) : flip f p = flip (g*f) (flip g p) := by
      rw [flip_flip,mul_right_comm,Int.units_mul_self,one_mul]
    rcases le_total ‖p.1.val‖ ‖p.2.val‖ with h | h
    · exact ⟨1,1,flip 1 p,by simpa [flip] using h,fun f a b => by rw [one_mul a,← hs]⟩
    · exact ⟨-1,1,flip (-1) p,by simpa [flip] using h,fun f a b => by rw [one_mul a,← hs]⟩
  split p hp q hq := by
    have hn (r : Disc i j × Disc i j) : 0 ≤ (‖r.1.val‖ + ‖r.2.val‖)/2 := by positivity
    have hd {r : Disc i j × Disc i j} (hr : ‖r.1.val‖ ≤ ‖r.2.val‖) :
        0 ≤ (‖r.2.val‖ - ‖r.1.val‖)/2 := div_nonneg (sub_nonneg.mpr hr) zero_le_two
    convert edge_split (hn p) (hd hp) (hn q) (hd hq)
      (e := fun x : (ℤˣ × Circle) × (ℤˣ × Circle) => x.1.1) (f := fun x => x.2.1)
      (a := fun x => x.1.2/x.2.2) (by fun_prop) (by fun_prop) (by fun_prop) using 3 with x y
    simp only [spin,inner_place,edge,flip_first _ _ fun u : Disc i j => ‖u.val‖,
      flip_second _ _ fun u : Disc i j => ‖u.val‖,div_div_div_comm x.1.2,mul_div_mul_comm x.1.2]
    ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Square
end
