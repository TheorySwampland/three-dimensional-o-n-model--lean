module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge.Orbit

/-! Read each prepared leg against the same vacuum pole. The even
and odd Gram factors then form a nonzero determinant whenever that leg
has positive energy and a nonzero scalar dipole coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial hiding step
open Dose.Leg
open Dose.Neutral (MatrixElement wedge)
open Dose.Leg.Insert (evenForm oddForm buffer)
open Dose.Neutral.Angular (step)
open scoped Topology InnerProductSpace

open Dose.Leg.Insert (site site_ne site_inside)
open Dose.Neutral.Angular (response)
open Stress.Fusion.Odd

variable {K : Kernel 2} {Δ d e c u : ℝ} {i : Fin 3} {E : Type}
  {Y : Option E → Magnetic K Δ} {v w : E} {x : Magnetic K Δ}

def Responds (i : Fin 3) (x : Magnetic K Δ) (d c : ℝ) : Prop :=
  ∀ (b : Bool) (t : ℝ), 0 < t → t < 1/4 →
    ⟪x,Dose.Leg.normalized (magneticExtension K) Δ Δ t
      (Dose.Leg.pole K Δ (signed b (site (Dose.Leg.pair i).1)))⟫_ℝ =
      Dose.Neutral.Angular.response c (d-2*Δ) (signed b (Buffer.shrink*t))

theorem vacuum (h : Dose.Leg.Geometry K Δ) (i : Fin 3) :
    Responds i (Dose.Leg.pole K Δ (site (Dose.Leg.pair i).1)) 0 1 := by
  intro b t ht ht'
  have ha : UnitRadius t := ⟨ht,ht'.le.trans (by norm_num)⟩
  have hh := h.pair_read (site_ne (Dose.Leg.pair i).1) (site_inside _) ha b
  rw [Insert.site_radius,show (1/2:ℝ)^2 = Buffer.shrink by norm_num [Buffer.shrink]] at hh
  rw [Dose.Neutral.Angular.response,one_mul,zero_sub]
  exact hh

theorem anchor (h : Dose.Leg.Geometry K Δ) (hy : Y none = Dose.Leg.pole K Δ (site (Dose.Leg.pair i).1))
    {a b : Option E → ℝ}
    (hm : ∀ x y, Tendsto (fun k => evenForm i Y k x y) atTop (𝓝 (a x * a y)) ∧
      Tendsto (fun k => oddForm i Y k x y) atTop (𝓝 (b x * b y)))
    {j : Option E} (hj : Responds i (Y j) d c) :
    a j * a none = c ∧ 4 * (b j * b none) = (2*Δ-d)*c := by
  rw [← neg_sub d (2*Δ)]
  refine Insert.extract (hm j none).1 (hm j none).2 ?_
  filter_upwards [Insert.small] with n hn
  have hs := split h i Y hn.2.1 j none
  have hbuf : Buffer.shrink * buffer n = Dose.Neutral.Angular.step n := by unfold Buffer.shrink buffer; ring
  have hp := hj true _ hn.2.1.1 hn.2.2
  have hn' := hj false _ hn.2.1.1 hn.2.2
  rw [hbuf] at hp hn'
  rw [← hs.1,← hs.2,matrix,matrix,hy,ite_eq_left rfl,ite_eq_right (by decide : false ≠ true),
    Insert.flip_site h,ite_eq_right (pair_ne i).1]
  exact ⟨hp,hn'⟩

private theorem nonzero {a b A B : ℝ} (hd : 0 < d) (hc : c ≠ 0)
    (ha : A*A = 1) (hb : 4*(B*B) = 2*Δ) (hf : a*A = c) (hg : 4*(b*B) = (2*Δ-d)*c) :
    a*B-b*A ≠ 0 := by
  intro h
  apply mul_ne_zero hd.ne' hc
  linear_combination 4*A*B*h - (a*A)*hb + 4*(b*B)*ha - 2*Δ*hf + hg

theorem separate (h : Dose.Leg.Geometry K Δ) (h₀ : 0 < Δ) (hΔ : Δ < 1)
    (hs : realSpan K Δ ≤ sector Δ (Magnet.state K Δ 0))
    (hf : FiniteDimensional ℝ (Band (magneticExtension K) Δ (Δ+1)))
    (hy : Y none = Dose.Leg.pole K Δ (site (Dose.Leg.pair i).1)) (hr : ∀ j, Y j ∈ realSpan K Δ)
    (hz : ∀ j, Balanced (Dose.Leg.pair i).2 (Y j))
    (hv : Responds i (Y (some v)) d c) (hw : Responds i (Y (some w)) e u)
    (hd : 0 < d) (he : 0 < e)
    (hm : ∀ᶠ k in atTop, ∀ s, wedge (matrix i Y k s) v w = 0) : c*u = 0 := by
  obtain ⟨a,b,hm'⟩ := Insert.modes h h₀ hΔ hs hf Y hr hz
  have hbase : Responds i (Y none) 0 1 := by rw [hy]; exact vacuum h i
  obtain ⟨ha,hb⟩ := anchor h hy hm' hbase
  rw [sub_zero,mul_one] at hb
  obtain ⟨hv₁,hv₂⟩ := anchor h hy hm' hv
  obtain ⟨hw₁,hw₂⟩ := anchor h hy hm' hw
  by_contra hn
  exact mul_ne_zero (nonzero hd (left_ne_zero_of_mul hn) ha hb hv₁ hv₂)
    (nonzero he (right_ne_zero_of_mul hn) ha hb hw₁ hw₂) (product h hm' hm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge
end
