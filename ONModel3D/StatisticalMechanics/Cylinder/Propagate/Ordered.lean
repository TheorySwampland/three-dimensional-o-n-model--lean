module

public import ONModel3D.StatisticalMechanics.Cylinder.Propagate.Result
public import ONModel3D.StatisticalMechanics.Cylinder.Radial.Result
public import ONModel3D.StatisticalMechanics.Cylinder.High.Ordered
public import ONModel3D.StatisticalMechanics.Cylinder.Pole.Result
import ONModel3D.StatisticalMechanics.Cylinder.Block.Result
import ONModel3D.StatisticalMechanics.Cylinder.Cone.Result
public import ONModel3D.StatisticalMechanics.Cylinder.Connected.Result
import ONModel3D.StatisticalMechanics.Cylinder.Frequency.Result
import ONModel3D.StatisticalMechanics.Cylinder.Infrared.Result
import ONModel3D.StatisticalMechanics.Cylinder.Longitudinal.Result
import ONModel3D.StatisticalMechanics.Cylinder.Mass.Result
import ONModel3D.StatisticalMechanics.Cylinder.Origin.Result
import ONModel3D.StatisticalMechanics.Cylinder.Propagate.Normalized
import ONModel3D.StatisticalMechanics.Cylinder.Taylor.Result
import Mathlib.Tactic

/-! The physical ordered ensemble supplies the differential estimate
and the high-field initial data. First work on a wider field interval,
then narrow it to absorb the losses at large frequencies. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Propagate

variable {N : ℕ+} {β ρ A d δ : ℝ}

theorem connected (hN : 2 ≤ N.val) (hβ : 0 < β) (hm : 0 < spontaneousMagnetization N β)
    (hρ : 0 < ρ) (M : ℕ) [NeZero M] (hd : 0 < d) (hd' : d < 1/1000) :
    Shape.Connected N β ρ (spontaneousMagnetization N β) M d ∧
      Connected.Riccati N β ρ (spontaneousMagnetization N β) M d :=
  Connected.result hρ hm hd'
    (Block.control hN hβ hρ hm (hd'.trans (by norm_num)) (Resistance.ordered hN hβ hm M)
      (Tail.radial_wide hN hβ hm M))
    (Cone.fourth N hβ.le hρ hm M) (Shape.rough hN hβ hρ hm hd)

theorem ordered (hN : 2 ≤ N.val) (hβ : 0 < β) (hm : 0 < spontaneousMagnetization N β)
    (h : Stiffness.ResponseLaw N β ρ A) (hd : 0 < d) (hd' : d < 1/1000)
    (hδ : 0 < δ) (hδ' : δ < d/256) (M : ℕ) [NeZero M] :
    Shape.Power N β ρ (spontaneousMagnetization N β) M δ (d/16) ∧
      Shape.Connected N β ρ (spontaneousMagnetization N β) M δ := by
  have hρ := h.onset.mpr hm
  have hb : BulkLimit N β ρ :=
    fun _ hj => Pole.tendsto_fieldStiffness hN hj.symm hβ hm h
  obtain ⟨hc,hr⟩ := connected hN hβ hm hρ M hd hd'
  obtain ⟨h₀,hh,_,ht⟩ := High.ordered hN hβ hm (Mass.bound M)
  have hB : M ≤ (Mass.bound M).val := Nat.le_mul_of_pos_left _ (by decide : 0 < 2)
  have hmom := Mass.close hN hβ hρ hm M ⟨h₀,hh,ht.separated⟩ hd (hd'.trans (by norm_num))
  have he := Taylor.expansion hN hβ hρ hm hd hd' hh hB ht hmom
  have hn := normalized hβ.le hρ hm hr (Origin.bound hN hβ hm hρ hd hd' hr hmom)
  have hw := weighted hN hβ hρ hm hd hd' he hn hb
  have hl := Longitudinal.bound hN hβ hm hρ hd hd' (Shape.rough hN hβ hρ hm hd) hc
  exact ⟨hw.power hl (Shape.rough hN hβ hρ hm hδ) hd hd' hδ hδ',
    (connected hN hβ hm hρ M hδ (by linarith only [hδ',hd'])).1⟩

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Propagate
