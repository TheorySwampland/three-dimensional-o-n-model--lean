module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Price.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Price.Exponential

/-! Local representatives add and scale with the usual first
moment costs. Their replacement identities only refer to tests
outside the common region. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Price

open Stress.Fixed

variable {Ω D I : Finset Site} {a : Site → ℝ} {X Y : Observable} {M N : ℝ}

theorem mean_abs_nonneg (D : Finset Site) (a : Site → ℝ) (X : Observable) :
    0 ≤ mean D a (fun σ => |X σ|) := by
  rw [mean_eq]
  exact div_nonneg (MeasureTheory.integral_nonneg fun σ =>
    mul_nonneg (abs_nonneg _) (weight_pos D a σ).le) (mass_pos D a).le

theorem Charged.mono (h : Charged Ω D I a X M) (hm : M ≤ N) : Charged Ω D I a X N := by
  obtain ⟨P,hP,hp,h₀,h₁⟩ := h.representative
  exact ⟨h.bounded,h.support,P,hP,hp,h₀.trans hm,h₁⟩

theorem Charged.smul (h : Charged Ω D I a X M) (r : ℝ) :
    Charged Ω D I a (r • X) (|r| * M) := by
  obtain ⟨P,hP,hp,h₀,h₁⟩ := h.representative
  refine ⟨h.bounded.smul r,fun _ _ e => congrArg (r • ·) (h.support e),r • P,hP.smul r,
    fun _ _ e => congrArg (r • ·) (hp e),?_,?_⟩
  · have he : (fun σ => |(r • P) σ|) = |r| • (fun σ => |P σ|) :=
      funext fun σ => abs_mul r (P σ)
    rw [he,mean_smul]
    exact mul_le_mul_of_nonneg_left h₀ (abs_nonneg _)
  intro Z hZ hz
  rw [smul_mul_assoc,smul_mul_assoc,mean_smul,mean_smul,h₁ Z hZ hz]

theorem Charged.add (h : Charged Ω D I a X M) (k : Charged Ω D I a Y N) :
    Charged Ω D I a (X+Y) (M+N) := by
  obtain ⟨P,hP,hp,h₀,h₁⟩ := h.representative
  obtain ⟨Q,hQ,hq,h₂,h₃⟩ := k.representative
  refine ⟨h.bounded.add k.bounded,fun _ _ e => congrArg₂ (· + ·) (h.support e) (k.support e),
    P+Q,hP.add hQ,fun _ _ e => congrArg₂ (· + ·) (hp e) (hq e),?_,?_⟩
  · refine (mean_mono D a (hP.add hQ).abs (hP.abs.add hQ.abs)
      (fun σ => abs_add_le _ _)).trans ?_
    rw [mean_add D a hP.abs hQ.abs]
    exact add_le_add h₀ h₂
  intro Z hZ hz
  rw [add_mul,add_mul,mean_add (X := X*Z) (Y := Y*Z) Ω a (h.bounded.mul hZ) (k.bounded.mul hZ),
    mean_add (X := P*Z) (Y := Q*Z) Ω a (hP.mul hZ) (hQ.mul hZ),h₁ Z hZ hz,h₃ Z hZ hz]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Price
