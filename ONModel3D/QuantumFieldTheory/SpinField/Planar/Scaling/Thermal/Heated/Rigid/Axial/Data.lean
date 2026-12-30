module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Axial.Anchor

/-! Select the primary, the first descendant and the scalar
insertion on the same realization. The exponent used for the
thermal unit is also the exponent of the dipole profile. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Axial

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial hiding step pole
open Stress.Fusion.Odd hiding site
open Dose.Leg
open Dose.Leg.Insert (site site_ne site_inside site_radius buffer prepare)
open Dose.Neutral.Dipole (base Profile)
open Dose.Neutral.Angular (step)
open NonGaussian.Pairing (WordBound)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Q : FieldLaw 2} {μ : Crossing.Spectrum} {Δ d e c t : ℝ}
    {i j k : Fin 3} {x y z : Magnetic K Δ}


open Dose.Sphere.Power (Leading)
open Dose.Neutral.Dipole (unitAxis axis_unit antipodal shot_axis)
open Infrared.Wedge.Ground (trace_mem vacuum_mem flow_mem)

structure Data (r : Bond.Radial Q Δ μ) (e : ℝ) (i : Fin 3) where
  detected : Bond.Detected Q Δ e
  line : Line r.K Δ i
  wick : WordBound Q
  pos : 0 < e
  ground : Magnetic r.K Δ
  profile : Profile r.K Δ e ground
  neutral : ground ∈ Insert.neutral r.K Δ
  response : Signature i (prepare r.K Δ e i ground) e ⟪ground,base r.K Δ⟫_ℝ

theorem neutral (h : Geometry K Δ) (hp : Profile K Δ e x) :
    x ∈ Insert.neutral K Δ := by
  have hx : base K Δ ∈ Insert.neutral K Δ := by
    rw [base,← shot_axis,Dose.Neutral.Dipole.shot,Dose.Neutral.Dipole.pairAt]
    exact (Insert.neutral K Δ).sub_mem
      (trace_mem K Δ (antipodal axis_unit (by norm_num) (by norm_num))) (vacuum_mem K Δ)
  refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto (Leading.limit hp) ?_
  filter_upwards [Layer.eventually_unit] with t ht
  exact Submodule.smul_mem _ _ (flow_mem h t ht _ hx)

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    (m : Horizon.Scale ν S hS p Q)

include m in
theorem data (i : Fin 3) :
    ∃ Δ e μ, ∃ r : Bond.Radial Q Δ μ, Nonempty (Data r e i) := by
  have b := m.base
  obtain ⟨Δ,e,hd,hΔ,hΔ',he,_⟩ := b.recovers.joint b.free b.nonzero m.mesh.1 m.mesh.2
  obtain ⟨L,μ,⟨r⟩,hL,hU,hV⟩ := hd
  have h := m.geometry r
  have hw := Bond.cluster_wick b.free hS b.nonzero m.realized.cluster
  have hh := Dose.Leg.full b.free b.nonzero b.recovers m.realized.cluster r
  have hs := real_sector b.free hS b.nonzero m.realized.cluster r h hh
  obtain ⟨_,_,hf⟩ := Dose.Sphere.count b.free b.nonzero b.recovers Current.bounded_twist
  obtain ⟨d,x,hp⟩ := Dose.Neutral.Dipole.profile r h hw (fun _ => (hf m.realized r _).1)
  have htest := (hp.test_iff r h).mp (Bond.Singlet.test r hw hL hU hV)
  obtain rfl : e = d := (Real.strictAnti_rpow_of_base_lt_one
    (by norm_num : (0:ℝ) < 1/2) (by norm_num)).injective htest
  have hc := neutral h hp
  have he' : 0 < e := by linarith only [he,hΔ]
  have h₀ : 0 < Δ := by linarith only [hΔ]
  obtain ⟨v,hv,hy,hn,hl⟩ :=
    h.descendant (hf m.realized r _).1 h₀ (by linarith only [hΔ']) hs i
  refine ⟨Δ,e,μ,r,⟨⟨⟨L,μ,⟨r⟩,hL,hU,hV⟩,⟨h,h₀,hs,v,hv,hy,hn,hl⟩,hw,he',x,hp,hc,?_⟩⟩⟩
  intro u t ht hu
  have ha : UnitRadius t := ⟨ht,hu.le.trans (by norm_num)⟩
  have hz : signed u (site i) ≠ 0 := by cases u <;> simp [signed,site_ne]
  have hz' : radius (signed u (site i)) < 1 := by
    cases u <;> simp [signed,radius_neg,site_inside]
  have hh : radius (t • signed u (site i)) < 1/4 := by
    rw [radius_smul ht.le]
    exact (mul_le_of_le_one_right ht.le hz'.le).trans_lt hu
  rw [h.flow_pole hz hz' ha,
    Insert.answer b.free hS b.nonzero m.realized.cluster r h hw hL hU i hc (Leading.eigen hp)
      he' le_rfl (smul_ne_zero ht.ne' hz) hh,Insert.polar i u ha]
  rfl

variable {r : Bond.Radial Q Δ μ} (D : Data r e i)

theorem Data.independent :
    ⟪pole r.K Δ (site i),Magnet.state r.K Δ 0⟫_ℝ * ⟪prepare r.K Δ e i D.ground,D.line.v⟫_ℝ ≠
      ⟪prepare r.K Δ e i D.ground,Magnet.state r.K Δ 0⟫_ℝ * ⟪pole r.K Δ (site i),D.line.v⟫_ℝ := by
  have hc := Leading.positive D.profile
  rw [real_inner_comm] at hc
  exact D.line.independent D.pos hc.ne' D.response

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Axial
end
