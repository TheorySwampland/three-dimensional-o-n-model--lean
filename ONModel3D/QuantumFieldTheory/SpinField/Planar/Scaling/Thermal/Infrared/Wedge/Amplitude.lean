module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge.Anchor

/-! Prepare a single spin on either of two neutral vectors. Each
endpoint may have its own energy, while the magnetic dimension and
reference dipole are fixed by the same law. -/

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

open Dose.Leg.Insert (site site_ne site_inside prepare)
open Dose.Neutral.Dipole (base)
open NonGaussian.Pairing (WordBound)
open Crossing (Spectrum)

variable {K : Kernel 2} {Δ d e : ℝ} {i j : Fin 3} {x y : Magnetic K Δ}

def DipoleLaw (K : Kernel 2) (Δ d : ℝ) (x : Magnetic K Δ) : Prop :=
  ∀ {v w : Point 2}, Good (![v,w] : Config 2 2) →
    ⟪x,state (magneticExtension K) Δ ![0,0] ![v,w]⟫_ℝ =
      radius (v-w)^(d-2*Δ) * ⟪x,base K Δ⟫_ℝ

def legs (i : Fin 3) (d e : ℝ) (x y : Magnetic K Δ) : Option Bool → Magnetic K Δ
  | none => Dose.Leg.pole K Δ (site (Dose.Leg.pair i).1)
  | some false => prepare K Δ d (Dose.Leg.pair i).1 x
  | some true => prepare K Δ e (Dose.Leg.pair i).1 y

variable {Q : FieldLaw 2} {μ : Spectrum} (r : Bond.Radial Q Δ μ)
    (h : Dose.Leg.Geometry r.K Δ) (hw : WordBound Q)
    {u : Magnetic r.K Δ} (hu : DipoleLaw r.K Δ d u)

include h hw hu

theorem amplitude (i : Fin 3) {v : Point 2} (hv : v ≠ 0) (hv' : radius v < 1/4) :
    ⟪prepare r.K Δ d i u,Dose.Leg.pole r.K Δ v⟫_ℝ =
      ⟪u,base r.K Δ⟫_ℝ * radius (axis i - (1/2:ℝ) • v)^(d-2*Δ) := by
  obtain ⟨a,b,_,_,_,hg,ha,hb,hr⟩ := Insert.configuration i hv hv'
  have hh : Good (![a+b,-a+b] : Config 2 2) := by
    rwa [show (![a+b,-a+b] : Config 2 2) = Dose.Neutral.Dipole.shift ![a,-a] b by
      funext k; fin_cases k <;> rfl]
  have he := hu hh
  rw [add_sub_add_right_eq_sub,radius_antipodal,hr,ha,hb] at he
  rw [Insert.single r h hw i d u hv (hv'.trans (by norm_num)),he]
  exact Insert.constant _ _ _ _ (Real.sqrt_nonneg _)

theorem transverse (hij : i ≠ j) :
    Balanced j (prepare r.K Δ d i u) := by
  filter_upwards [eventually_mem_set.mpr (Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/4))]
    with t ht
  have ht' : UnitRadius t := ⟨ht.1,ht.2.le.trans (by norm_num)⟩
  have hp : radius (t • location j) < 1/4 := by
    rw [radius_smul ht.1.le]
    exact (mul_le_of_le_one_right ht.1.le (pole_inside j).le).trans_lt ht.2
  have hn : radius (t • -location j) < 1/4 := by rwa [smul_neg,radius_neg]
  apply mul_left_cancel₀ (inv_ne_zero (Real.rpow_pos_of_pos ht.1 Δ).ne')
  rw [← real_inner_smul_right,← real_inner_smul_right]
  change ⟪prepare r.K Δ d i u,Dose.Leg.normalized (magneticExtension r.K) Δ Δ t
      (Dose.Leg.pole r.K Δ (location j))⟫_ℝ =
    ⟪prepare r.K Δ d i u,Dose.Leg.normalized (magneticExtension r.K) Δ Δ t
      (Dose.Leg.pole r.K Δ (-location j))⟫_ℝ
  rw [h.flow_pole (pole_ne j) (pole_inside j) ht',
    h.flow_pole (neg_ne_zero.mpr (pole_ne j)) (by rw [radius_neg]; exact pole_inside j) ht',
    amplitude r h hw hu i (smul_ne_zero ht.1.ne' (pole_ne j)) hp,
    amplitude r h hw hu i (smul_ne_zero ht.1.ne' (neg_ne_zero.mpr (pole_ne j))) hn,
    Insert.transverse hij]

theorem responds (i : Fin 3) :
    Responds i (prepare r.K Δ d (Dose.Leg.pair i).1 u) d ⟪u,base r.K Δ⟫_ℝ := by
  intro b t ht ht'
  let j := (Dose.Leg.pair i).1
  have ha : UnitRadius t := ⟨ht,ht'.le.trans (by norm_num)⟩
  have hy : signed b (site j) ≠ 0 := by cases b <;> simp [signed,site_ne]
  have hy' : radius (signed b (site j)) < 1 := by
    cases b <;> simp [signed,radius_neg,site_inside]
  have hh : radius (t • signed b (site j)) < 1/4 := by
    rw [radius_smul ht.le]
    exact (mul_le_of_le_one_right ht.le hy'.le).trans_lt ht'
  rw [h.flow_pole hy hy' ha,amplitude r h hw hu _ (smul_ne_zero ht.ne' hy) hh,
    Insert.polar j b ha]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge
end
