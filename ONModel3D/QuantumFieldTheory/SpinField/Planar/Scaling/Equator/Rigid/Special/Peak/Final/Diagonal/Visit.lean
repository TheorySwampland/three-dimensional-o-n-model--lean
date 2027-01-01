module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Diagonal.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Rate.Target
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Uniform comparison costs on a prescribed curvature
band. The growth exponent is independent of the rates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Source.Motion Source.Insertion
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Diagonal

variable {F : Frame} {w : Window} {u t s : ℝ} {W ω b : Point 2 → ℝ}

open Metric
variable {x y c : Point 2} {τ δ m n r₀ v ε H A E J K h : ℝ}

open Equator.Quiet.Profile (codim)
open Source.Lattice (chartDecay chartDecay_pos)
variable {d : Point 2} {B G : ℝ}

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {o : Scene hν hS hp} {r : Rates} {γ C₀ L M T : ℝ}
open Peak (Sample)
open Peak.Exchange (band band_mono)

def Reading (o : Scene hν hS hp) (r : Rates) (γ L : ℝ) (z : Sample) :=
  let M := o.depth z.L z.R z.j
  ∀ t ∈ Icc (0:ℝ) 1, ∀ s ∈ Peak.Exchange.band (γ*M), Price (o.frame r z.L z.R z.j)
    (o.window r z.L z.R z.j) t s (exp (γ*M)) (exp (L*(γ*M)))

def Uniform (o : Scene hν hS hp) :=
  ∃ L ≥ (1:ℝ), ∃ δ ∈ Ioc (0:ℝ) 1, ∃ C₀ ≥ (1:ℝ), ∀ r, o.Room r δ C₀ →
    ∀ γ ∈ Ioc (0:ℝ) (δ*r.b_f), o.Late (Reading o r γ L)

theorem optics (hs : s ∈ Peak.Exchange.band m) : Optics.Range (exp m) s := by
  have he := exp_le_exp.mp (hs.1.trans hs.2)
  have hp := (exp_pos _).trans_le hs.1
  exact ⟨one_le_exp (by linarith only [he]),hp,hs.2,
    (inv_le_comm₀ hp (exp_pos _)).mpr (by rw [← exp_neg]; exact hs.1)⟩

theorem visit (hb : Optics.Constants ν B) (ht : 1 ≤ T)
    (hc : ∀ m ≥ (1:ℝ), cost B (exp m) ≤ exp (K*m))
    (hf : 0 < r.b_f) (hg : 0 < γ)
    {N η : ℝ} (hη : 0 < η) (he : Single.Estimate o r T γ N η) :
    o.Late (Reading o r γ (K+(T+1))) := by
  have hm : ∀ᶠ M : ℝ in atTop, 1 ≤ γ*M ∧ T*(o.R.K+2) ≤ exp (γ*M) := by
    have hx := tendsto_id.const_mul_atTop hg
    exact (hx.eventually_ge_atTop _).and ((tendsto_exp_atTop.comp hx).eventually_ge_atTop _)
  have hu : o.Late fun z => N ≤ z.depth ∧ z.ν ≤ η := ⟨N,η,hη,fun _ _ h₁ h₂ => ⟨h₁,h₂⟩⟩
  refine (hu.and ((Scene.Late.depth o o.threshold).and (Rate.late o hm))).mono ?_
  rintro z hz ⟨⟨hn,hv⟩,hd,hx,hp⟩
  obtain ⟨hM,hz₀,_⟩ := Scene.interior hz hd
  let M := o.depth z.L z.R z.j
  intro t h₁ σ h₂
  have hi := (he z hz hn hv t ⟨h₁.1,h₁.2.trans (le_add_of_nonneg_right
    (mul_nonneg (by positivity) hM))⟩ σ h₂).1
  rw [mul_assoc T γ] at hi
  have h₀ := Rate.cost_upper hz hM hz₀ ht hp
  have hi' : Inputs (o.frame r z.L z.R z.j) (o.window r z.L z.R z.j) t σ (exp (γ*M))
      B (T*o.size z*exp (T*(γ*M))) :=
    ⟨hb,one_le_exp (mul_nonneg hf.le hM),optics h₂,h₁,hi⟩
  refine (hi'.price h₀.1).mono (exp_pos _).le ?_
  rw [add_mul,exp_add]
  exact mul_le_mul (hc _ hx) h₀.2 h₀.1 (exp_pos _).le

theorem uniform (h : Single.General o) : Uniform o := by
  obtain ⟨B,hb⟩ := Optics.constants hν
  obtain ⟨K,hk,hc⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (Band.eventual_price (moderate hb.price.1))).exists
  obtain ⟨d,hd,C,hC,T,hT,hh⟩ := h
  refine ⟨K+(T+1),by linarith only [hk,hT],d,hd,C,hC,fun r hr γ hγ => ?_⟩
  obtain ⟨N,η,hη,he⟩ := hh r hr γ hγ
  exact visit hb hT hc hr.field.1 hγ.1 hη he

end Diagonal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
