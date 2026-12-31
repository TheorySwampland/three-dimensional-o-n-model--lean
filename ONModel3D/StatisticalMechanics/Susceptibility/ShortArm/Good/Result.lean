module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Good.Measure
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Good.Source
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Compare.Definition
import ONModel3D.StatisticalMechanics.ExternalField.Mixed.Action
import ONModel3D.StatisticalMechanics.Cylinder

/-! Exterior records with zero contacts preserve the comparison with
the free Laplace mean. The outer radius may be chosen after the inner one. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Good

open Filter Cut
open ExternalField (Profile axial source)
open ShortArm.Flag (Bond)
open PhaseDiagram.Decay.Radial (rad mem_box_iff)

variable {N : ℕ+} {β h g ε : ℝ} {a j : Fin N} {r R : ℕ}
  {S : Finset Site} {w b : Profile N} {D : Finset Bond}

/-- The finite comparison uses the same factor for the test and the
constant one. Thus its error is relative to the mass of the record. -/
theorem bound (hf : Free β a j h) (he : Exchange β a) (haj : a ≠ j)
    (hR : r < R) (hs : ∀ x ∉ box r, b x = 0)
    (hm : ∀ (K : Type) [Fintype K] (v : Profile N) (J : K → ↥(box r) → ℝ),
      Wire.Data β a j h r v J →
        |LeeYang.mean (Wire.action β a (box r) v J)
          (fun σ => Real.exp (source (box r) b 0 σ)) - g| ≤ ε)
    (hw : ∀ x, rad x < R → w x = axial j h x)
    (hD : D ⊆ outer (box R) (box r)) (hc : contacts R r D = 0) :
    let B := outer (box R) (box r)
    let m := mass β a (box R) w B D (fun _ => 1)
    |mass β a (box R) w B D (fun σ => Real.exp (source (box R) b 0 σ)) - g * m| ≤ ε * m := by
  have hi : cube 0 r ⊆ box R := by
    rw [center]
    exact fun _ hx => mem_box_iff.mpr ((mem_box_iff.mp hx).trans hR.le)
  have ha (x : Site) (hx : rad x < R) : w x a = 0 := by
    simp [hw x hx, axial, haj]
  obtain ⟨ψ,hψ,hcomp⟩ := exchange he hR ha hD hc
  have h₀ := hcomp (fun _ => 1) continuous_const (fun _ _ _ => rfl) (fun _ => zero_le_one)
  have h₁ := hcomp _ (ExternalField.Mixed.continuous_source _ _ _).rexp
    (inside hi hs) (fun _ => (Real.exp_pos _).le)
  have hw' (x : Site) (hx : x ∈ cube 0 r) : strip a w x = axial j h x := by
    rw [center, mem_box_iff] at hx
    funext k
    by_cases hk : k = a <;> simp [strip, hk, hw x (hx.trans_lt hR), axial, haj]
  have hb := free hf hi (w := strip a w) (fun x => by simp [strip]) hw'
    (D := D) (by rwa [center]) (ψ := ψ) (by rwa [center])
    (ExternalField.Mixed.continuous_source _ _ _).rexp hm
  simp only [source_take hi hs] at hb
  simp only [center] at hb
  simp only [mul_one] at h₀
  dsimp only
  rw [h₀,h₁]
  exact hb

theorem eventually (hf : Free β a j h) (he : Exchange β a) (haj : a ≠ j)
    (hM : Compare.Match β a j h) (hs : ∀ x ∉ S, b x = 0) (ha : ∀ x, b x a = 0)
    (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ r R : ℕ, 2*n ≤ r → r ≤ n^8 → r < R →
      ∀ w : Profile N, (∀ x, rad x < R → w x = axial j h x) →
      ∀ D ⊆ outer (box R) (box r), contacts R r D = 0 →
        let B := outer (box R) (box r)
        let m := mass β a (box R) w B D (fun _ => 1)
        let g := LeeYang.mean (ExternalField.action β (box r) (axial j h) 0)
          (fun σ => Real.exp (source (box r) b 0 σ))
        |mass β a (box R) w B D (fun σ => Real.exp (source (box R) b 0 σ)) - g * m| ≤ ε * m := by
  filter_upwards [eventually_subset_box S, hM S b hs ha ε hε] with n hn hm r R hr hr' hR w hw D hD hc
  have hn' : n ≤ r := by omega
  have hsub : S ⊆ box r :=
    fun _ hx => mem_box_iff.mpr ((mem_box_iff.mp (hn hx)).trans hn')
  exact bound hf he haj hR (fun x hx => hs x (mt (@hsub x) hx)) (hm r hr hr') hw hD hc

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Good
