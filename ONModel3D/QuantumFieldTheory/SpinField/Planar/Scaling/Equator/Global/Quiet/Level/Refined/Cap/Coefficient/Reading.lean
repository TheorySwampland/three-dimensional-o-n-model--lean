module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Assembly.Principal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Coefficient.Heights
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Quest.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Limit

/-! Realize the limit of a principal column as a paired functional. On every prepared scene this functional is exactly the three head terms plus the limiting edge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Coefficient

open Filter Set Metric
open Twist.Assembly (Principal)
open Congruence (Scene)
open Refined.Dyadic (step)
open Refined.Transverse (Circles)
open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Geometry.Wedge (Motion)
open scoped Topology InnerProductSpace
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {x y z Ω : H} {B : VonNeumannAlgebra H}
    {u : Cyclic B Ω} {v : Cyclic B.commutant Ω}
    {K : Submodule ℂ H} {κ t r i o δ : ℝ}
    {M : Set ℂ → VonNeumannAlgebra H} {F : ℕ → H → ℝ} {W : ℕ → H}
local notation "M₁" => planeNet G.net


theorem single_valued {w : H} (hy : Quarter.Pairs u v x y 1)
    (hw : Quarter.Pairs u v x w 1) : y = w := by
  apply Nest.unique (r := u) (t := v)
  intro A hA
  rw [← inner_conj_symm y (Quarter.test u v A (Real.pi/2)),
    ← inner_conj_symm w (Quarter.test u v A (Real.pi/2))]
  have he := hy A hA
  have hf := hw A hA
  rw [Complex.ofReal_one,one_mul] at he hf
  rw [← he,← hf]

variable [K.HasOrthogonalProjection]

theorem measured (h : Principal M Ω K κ t r i o u v F W z)
    (hx : ‖x‖ = 1) (hy : y ∈ K) (hp : Quarter.Pairs u v x y 1) :
    ⟪z,y⟫_ℂ = ((⟪z,y⟫_ℂ).re:ℂ) ∧
    Window.Series M x Ω κ (step t) (ball 0 r) (Window.ring 0 i o)
      (fun n => (⟪W n,y⟫_ℂ).re - Window.front M x Ω 0 r i o) ∧
    Tendsto (fun n => (⟪W n,y⟫_ℂ).re) atTop (𝓝 (⟪z,y⟫_ℂ).re) := by
  have ht : Tendsto (fun n => ⟪W n,y⟫_ℂ) atTop (𝓝 ⟪z,y⟫_ℂ) :=
    (h.limit.inner (𝕜 := ℂ) tendsto_const_nhds).congr fun n => Quest.tested hy (W n)
  have hr := (Complex.continuous_re.tendsto _).comp ht
  refine ⟨tendsto_nhds_unique_of_eventuallyEq ht hr.ofReal ?_,?_,hr⟩
  · filter_upwards [h.reading] with n hn
    obtain ⟨_,_,_,_,_,_,he⟩ := hn _ _ hx hp
    change ⟪W n,y⟫_ℂ = ((⟪W n,y⟫_ℂ).re:ℂ)
    rw [he,Complex.ofReal_re]
  filter_upwards [h.reading] with n hn
  obtain ⟨ι,h₁,h₂,D,l,hh,he⟩ := hn _ _ hx hp
  exact ⟨ι,h₁,h₂,D,l,hh,by rw [he,Complex.ofReal_re,add_sub_cancel_left]⟩

variable [TopologicalSpace.SeparableSpace H] {u' : Cyclic B G.vacuum}
    {v' : Cyclic B.commutant G.vacuum}

theorem read_scene (h : Principal M₁ G.vacuum K κ t r i o u' v' F W z)
    (hr : 0 < r) (ht : t ∈ Ioo (1:ℝ) 2)
    (hx : Scene G x 1 κ) (hp : Quarter.Pairs u' v' x y 1) (hy : y ∈ K) :
    (⟪z,y⟫_ℂ).re = Window.innerForm M₁ G.vacuum κ (step t) 0 r i o x := by
  obtain ⟨_,hv,he⟩ := measured h hx.unit hy hp
  have hs := hx.state
  have hd := hx.decay
  rw [← placed_one M₁] at hv ⊢
  obtain ⟨J,hJ,hj⟩ := h.aligned
  have ht' := zero_lt_one.trans ht.1
  have hb := Dyadic.budget hd ht' hx.ratio hJ hj
  have hh := Window.Plan.of_budget (Reading.Detects.placed hs.actual hs.scale)
    (Dyadic.tends ht') hb (Window.ring 0 i o)
  have hv' := Window.limit hs (Circles.ball 0 hr) hh hv
  have hf := tendsto_nhds_unique (he.sub_const _) hv'
  rw [Window.innerForm,Window.form,Window.mass_unit hx.unit,← hf,Window.front,add_sub_cancel]

theorem readings (h : Principal M₁ G.vacuum K κ t r i o u' v' F W z)
    (hr : 0 < r) (ht : t ∈ Ioo (1:ℝ) 2) :
    ∃ f : H → ℝ, Quest.Value u' v' K f z ∧
      ∀ x, Scene G x 1 κ → Cross.Matches u' v' K x →
        f x = Window.innerForm M₁ G.vacuum κ (step t) 0 r i o x := by
  classical
  let f (x : H) := if hx : Cross.Matches u' v' K x then (⟪z,hx.choose⟫_ℂ).re else 0
  refine ⟨f,fun x y hp hx hy => ?_,fun x hx ha => ?_⟩
  · have he : Cross.Matches u' v' K x := ⟨y,hy,hp⟩
    unfold f
    rw [dite_eq_left he,single_valued he.choose_spec.2 hp]
    exact (measured h hx hy hp).1
  unfold f
  rw [dite_eq_left ha]
  exact read_scene h hr ht hx ha.choose_spec.2 ha.choose_spec.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Coefficient
end
