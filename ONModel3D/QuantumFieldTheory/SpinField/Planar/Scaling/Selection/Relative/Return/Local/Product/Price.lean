module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Price.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Split.Estimate

/-! The physical posterior separates all labels in one block step
with arbitrary polynomial decay in the common separation. Finite
scales use the uniform moment bound without separation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Product

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet)
open Module MvPowerSeries Finset
open LocalTest (regular blend)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "b" => (width m:ℝ)

open Band.Path (amount amount_mono amount_nonneg)
open Stress.Fixed.Construction.Mesh.Root.Block (width_pos)

variable {M q k p : ℕ} {K θ ρ : ℝ} {J H : List (Fin q)}
    {F G : (Fin q → Series (Fin r) (regular v.fixed)) → (Fin q → Site) →
      Series (Fin r) (regular v.fixed)}

open Band.Path (reportDivisor reportIndex report_gap report_far_window)
open Meet.Reading
open Filter

theorem decay_split (s : Setup v r) (M : ℕ) (K : ℝ)
    (pivot : Fin q) (J : List (Fin q)) (hJ : (pivot::J).Nodup) :
    DecaysAt v M K (pivot::J)
      (fun f y => splitError s J (f pivot) f (fun i => width m • (y i-y pivot))) := by
  intro k p hp θ hθ
  obtain ⟨w,hw⟩ := common_decay m (one_lt_two.trans v.wide) hθ
  obtain ⟨K₀,hK⟩ := exists_nat_ge (4*K)
  obtain ⟨hne,hJ'⟩ := List.nodup_cons.mp hJ
  have hpiv (i) (hi : i ∈ J) : i ≠ pivot := fun h => hne (h ▸ hi)
  obtain ⟨l,j,hj,C,hC,he⟩ := splitError_amount s J hJ' K₀ M k p w hp
  obtain ⟨j₀,hj₀⟩ := eventually_atTop.mp he
  let D := (Jet.box (Fin r) M).sup Finsupp.degree
  have hm : 1 ≤ m := by
    have h : 2 < width m := by exact_mod_cast v.wide
    unfold width at h
    omega
  obtain ⟨N,hN,hn⟩ := report_gap hm m D j₀
  refine Price.fill (N := N) ?_ hθ (growth_split s pivot J) hp
  refine ⟨l,j,hj,C*(reportDivisor m D:ℝ)^w,by positivity,?_⟩
  intro n hn' y hy f B hB
  have hl := hn n hn'
  have hpos : 0 < n := hN.trans hn'
  obtain ⟨hg,_,hr⟩ := report_far_window hK hy.radius (hy.gap hpos) hl pivot (width_pos m)
  have ht (d : Fin r →₀ ℕ) (hd : d ∈ Jet.box (Fin r) M) (i) (hi : i ∈ J) :
      (threshold m K₀ d.degree (reportIndex m m D n):ℝ) < ‖width m • (y i-y pivot)‖ :=
    common_window hK hy hpos (le_sup (f := Finsupp.degree) hd) hl i pivot (hpiv i hi)
  have hx := hj₀ _ hg (f pivot) f (fun i => width m • (y i-y pivot))
    (fun i _ t h => hr i t (hpiv t h)) ht
  let B₀ := fun i => amount v M l j (f i)
  have hh : ((pivot::J).map B₀).prod ≤ ((pivot::J).map B).prod :=
    List.prod_map_le_prod_map₀ _ _ (fun _ _ => amount_nonneg ..) (fun i _ => hB i)
  have h₀ : 0 ≤ ((pivot::J).map B₀).prod :=
    List.prod_nonneg fun z hz => by
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
      exact amount_nonneg ..
  rw [List.map_cons,List.prod_cons] at hh h₀
  refine hx.trans (mul_le_mul ?_ hh h₀ (by positivity))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hw D n) hC

theorem step_decay (s : Setup v r) (M : ℕ) (K : ℝ)
    (J : List (Fin q)) (hJ : J.Nodup) :
    DecaysAt v M K J (stepError s J) :=
  decay_step s J hJ (decay_split s M K)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Product
end
